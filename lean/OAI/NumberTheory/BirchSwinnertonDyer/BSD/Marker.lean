module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace P2.Pole

/-- Positive time support. -/
def times (a : Pole) : Set ℝ := {x | ∃ c, 0 < a (.inr ⟨x,c⟩)}

lemma times_mono {a b : Pole} (le : a ≤ b) : a.times ⊆ b.times :=
  fun _ ⟨_,h⟩ => ⟨_,h.trans_le (le _)⟩

end P2.Pole

namespace P4.Time
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-! ### Zone restrictions -/

namespace Zone
open Classical

private lemma stencil (U : Zone) (B : ℝ) :
    ∃ p : Pole, ∀ z, |z.t| < B → p (.inr z) = if z.t ∈ U then 1 else 0 := by
  refine Exists.elim (U.tidy.generate
    (fun s => ∃ p : Pole, ∀ z : TimeAxis, |z.t| < B →
      p (.inr z) = if z.t ∈ s then 1 else 0)
    ?_ ⟨0,by simp⟩ ?_ B) ?_
  · refine ⟨Pole.band (-B) B,fun z hz => ?_⟩
    obtain ⟨l,h⟩ := abs_lt.mp hz
    simp [Pole.band_inr,l.le,h]
  · rintro c s t ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨Pole.band c B * p + Pole.band (-B) c * q,fun z hz => ?_⟩
    obtain ⟨l,h⟩ := abs_lt.mp hz
    by_cases e : c ≤ z.t <;>
      simp [Pole.band_inr,hp z hz,hq z hz,l.le,h,e,← not_le]
  · rintro _ ⟨⟨p,h⟩,e⟩
    exact ⟨p,fun z hz => (h z hz).trans (if_congr (e _ hz.le).symm rfl rfl)⟩

/-- Restrict to a time step (discarding pin component). -/
@[no_expose] def cut (U : Zone) (p : Pole) : Pole :=
  Pole.ofFun (Sum.elim (0 : AbsPlace → ℝ) (fun z => if z.t ∈ U then p (.inr z) else 0))

private lemma cut_apply (U : Zone) (p : Pole) (l) :
    U.cut p l = Sum.elim (0 : AbsPlace → ℝ) (fun z => if z.t ∈ U then p (.inr z) else 0) l := by
  obtain ⟨B,_,b⟩ := p.exists_timeBound
  obtain ⟨s,h⟩ := stencil U B
  have k (l) :
      (s * p.anchor) l = Sum.elim (0 : AbsPlace → ℝ) (fun z => if z.t ∈ U then p (.inr z) else 0) l := by
    cases l with
    | inl => simp
    | inr z =>
      by_cases hz : p (.inr z) = 0
      · simp [hz]
      simp [h z (b z hz)]
  rw [cut, Pole.ofFun_eq _ k, k]


variable (U V : Zone) (p : Pole)

@[simp] lemma cut_inl (w) : U.cut p (.inl w) = 0 := cut_apply ..

lemma cut_inr (z) :
    U.cut p (.inr z) = if z.t ∈ U then p (.inr z) else 0 :=
  cut_apply ..

lemma anchor : (U.cut p).IsAnchor := U.cut_inl p

lemma level {F} (h : p.AtLevel F) : (U.cut p).AtLevel F where
  place _ _ _ := by simp
  time u v e := by
    have : u.t = v.t := by simpa using congrArg TimeType.t e
    rw [cut_inr, cut_inr, this, h.time e]

@[simp] lemma cut_bot : (⊥ : Zone).cut p = 0 := by
  ext (_|z) <;> simp [cut_inr]

lemma cut_inter : (U ∩ V).cut p = U.cut (V.cut p) := by
  ext (_|z)
  · simp
  by_cases h : z.t ∈ U <;> simp [cut_inr,h]

lemma times {x} : x ∈ (U.cut p).times ↔ x ∈ U ∧ x ∈ p.times := by
  by_cases h : x ∈ U <;> simp [Pole.times,cut_inr,h]

lemma apart_cut (q) : apart (U.cut p) (Uᶜ.cut q) := by
  rintro (_|z)
  · exact Or.inl (U.cut_inl ..)
  by_cases h : z.t ∈ U <;> simp [cut_inr,h]

variable {p}

lemma cut_nonneg (h : 0 ≤ p) : 0 ≤ U.cut p := by
  rintro (_|z)
  · simp
  rw [cut_inr]; exact ite_nonneg (h _) le_rfl

lemma cut_le (h : 0 ≤ p) : U.cut p ≤ p := by
  rintro (_|z)
  · rw [cut_inl]; exact h _
  rw [cut_inr]
  split
  · exact le_rfl
  · exact h _

lemma cut_compl (h : p.IsAnchor) :
    U.cut p + Uᶜ.cut p = p := by
  ext (_|z)
  · simp [h _]
  by_cases m : z.t ∈ U <;> simp [cut_inr,m]

/-- Rectangle missing all seam times: after marking its left interval,
only a marker on the complementary right interval is required. -/
lemma miss {q : Seam} {a b : Pole} (h : q.Side a b)
    (d : ∀ x ∈ U, ∀ y ∈ V, x-y ∉ q.times) :
    q.Side (U.cut a) (Vᶜ.cut b) := by
  refine ⟨U.anchor _, Vᶜ.anchor _, fun u v m n => ?_⟩
  have mu := (Pole.thick_pos _ _).mp n
  have mx := ((U.times a).mp ⟨_,mu⟩).1
  have ny : v.t ∉ V := by
    have mt := Seam.mem_times ((Profile.thick_pos _ _ _).mp m)
    exact fun z => d _ mx _ z (by simpa using mt)
  have tu : (U.cut a).thick u = a.thick u := by simp [Pole.thick,cut_inr,mx]
  have tv : (Vᶜ.cut b).thick v = b.thick v := by simp [Pole.thick,cut_inr,ny]
  rw [tu,tv]
  rw [tu] at n
  exact h.bound u v m n

end Zone

/-! ### Marker families -/

variable {I J : Type} {u : I → ℝ} {v : J → ℝ}

structure Marker (u : I → ℝ) where
  val : I → Pole
  nonneg (i) : 0 ≤ val i
  anchor (i) : (val i).IsAnchor
  ctrl : Controlled u val
  radius : ∃ L, Lin u L ∧ ∀ i, ∀ x ∈ (val i).times, |x| ≤ L i

namespace Marker

instance : CoeFun (Marker u) (fun _ => I → Pole) := ⟨val⟩

@[ext] lemma ext {a b : Marker u} (h : ∀ i, a i = b i) : a = b := by
  cases a; cases b; cases funext h; rfl

variable (a b : Marker u)

/-- As a controlled pole. -/
def pole : Ctrl u Pole := ⟨a,a.ctrl⟩

lemma pole_nonneg : 0 ≤ a.pole := a.nonneg

def reindex (r : J → I) (hr : Lin v (u ∘ r)) : Marker v where
  val j := a (r j)
  nonneg _ := a.nonneg _
  anchor _ := a.anchor _
  ctrl := a.ctrl.reindex r hr
  radius := by
    obtain ⟨_,h,b⟩ := a.radius
    exact ⟨_,(h.comp r).mono hr,fun _ => b _⟩

variable (U V : I → Zone)

def cut : Marker u where
  val i := (U i).cut (a i)
  nonneg i := (U i).cut_nonneg (a.nonneg _)
  anchor i := (U i).anchor _
  ctrl := by
    apply a.ctrl.pole_of_le
    · intro i
      rw [abs_of_nonneg (a.nonneg i), abs_of_nonneg ((U i).cut_nonneg (a.nonneg i))]
      exact (U i).cut_le (a.nonneg i)
    · obtain ⟨F,k⟩ := a.ctrl.pole_level
      exact ⟨F,fun i => (U i).level _ (k i)⟩
  radius := by
    obtain ⟨_,h,b⟩ := a.radius
    exact ⟨_,h,fun i x m => b i x (((U i).times _).mp m).2⟩

lemma cut_le : (a.cut U).pole ≤ a.pole :=
  fun i => (U i).cut_le (a.nonneg _)

lemma cut_apart :
    apart (a.cut U).pole (b.cut (fun i => (U i)ᶜ)).pole :=
  fun i => (U i).apart_cut _ _

lemma cut_bot : (a.cut fun _ => ⊥).pole = 0 := by
  exact Ctrl.ext (funext fun i => Zone.cut_bot (a i))

lemma cut_compl :
    (a.cut U).pole + (a.cut fun i => (U i)ᶜ).pole = a.pole :=
  Ctrl.ext (funext fun i => (U i).cut_compl (a.anchor _))

lemma cut_inter :
    (a.cut fun i => U i ∩ V i) = (a.cut V).cut U :=
  ext fun i => (U i).cut_inter (V i) _


def add : Marker u where
  val i := a i + b i
  nonneg i := add_nonneg (a.nonneg _) (b.nonneg i)
  anchor i x := by simp [a.anchor i x,b.anchor i x]
  ctrl := a.ctrl.add b.ctrl
  radius := by
    obtain ⟨_,h,k⟩ := a.radius
    obtain ⟨_,l,j⟩ := b.radius
    refine ⟨_,h.max l,?_⟩
    rintro i x ⟨c,m⟩
    rw [Pole.add_apply] at m
    rcases lt_or_ge 0 (a i (.inr ⟨x,c⟩)) with e|e
    · exact le_max_of_le_left (k i _ ⟨_,e⟩)
    exact le_max_of_le_right (j i _ ⟨_,m.trans_le (add_le_of_nonpos_left e)⟩)

instance : Add (Marker u) := ⟨add⟩

lemma pole_add : (a+b).pole = a.pole + b.pole := rfl

lemma left : a.pole ≤ (a+b).pole := le_add_of_nonneg_right b.pole_nonneg

lemma right : b.pole ≤ (a+b).pole := le_add_of_nonneg_left a.pole_nonneg

def scale {c : I → ℝ} (hc : ExpLin u c) (k : ∀ i, 0 ≤ c i) : Marker u where
  val i := c i • a i
  nonneg i _ := mul_nonneg (k i) (a.nonneg i _)
  anchor i x := by simp [a.anchor i x]
  ctrl := a.ctrl.pole_smul hc
  radius := by
    obtain ⟨_,h,g⟩ := a.radius
    exact ⟨_,h,fun i x ⟨_,m⟩ => g i x ⟨_,pos_of_mul_pos_right m (k i)⟩⟩
def band {L R : I → ℝ} (l : Lin u L) (r : Lin u R) : Marker u where
  val i := Pole.band (L i) (R i)
  nonneg _ := Pole.band_nonneg _ _
  anchor _ := Pole.isAnchor_band _ _
  ctrl := .pole_band l.expLin r.expLin
  radius := by
    refine ⟨_,l.neg.max r,?_⟩
    rintro i x ⟨_,m⟩
    rw [Pole.band_inr] at m
    split at m
    · rename_i h
      exact abs_le'.mpr ⟨le_max_of_le_right h.2.le,
        le_max_of_le_left (neg_le_neg h.1)⟩
    · exact (lt_irrefl _ m).elim

lemma deep {c : I → ℝ} (hc : ExpLin u c) :
    ∃ a : Marker u, (∀ i, c i ≤ (a i).width) ∧ (∀ i, (a i).times ⊆ Set.Ico 0 1) := by
  refine ⟨(band (.const u 0) (.const u 1)).scale hc.abs (fun _ => abs_nonneg _), fun i => ?_, ?_⟩
  · simpa [band, scale] using le_abs_self (c i)
  · rintro i t ⟨_,m⟩
    dsimp [scale,band] at m
    by_contra e
    simp [Pole.band_inr,e] at m

/-- Transfer a marker across a seam. -/
lemma transfer {p : I → Seam} (hp : Controlled u p) (hs : Seam.Short u p) :
    ∃ b : Marker u, ∀ i, (p i).Side (a i) (b i) := by
  obtain ⟨B,hb,k⟩ := a.ctrl.pole_bound
  obtain ⟨A,ha,l⟩ := a.radius
  obtain ⟨L,hl,h⟩ := hs
  have hd := hp.seam_decay_of_le le_rfl
  let D i := (p i).decayNorm (1/2) 0
  let c i := Real.exp (L i) * (D i + B i)
  have c0 i : 0 ≤ c i :=
    mul_nonneg (Real.exp_nonneg _) (add_nonneg (Profile.decayNorm_nonneg ..) (k i).nonneg)
  have hc : ExpLin u c := hl.exp.mul ((hd.norm 0).add hb)
  refine ⟨(band (ha.add hl).neg ((ha.add hl).add (.const _ 1))).scale hc c0,
    fun i => ⟨a.anchor i, ?_, fun x y mp ma => ?_⟩⟩
  · apply Marker.anchor
  have pm := (Profile.thick_pos _ _ _).mp mp
  have am := (Pole.thick_pos _ _).mp ma
  have lt := l i x.t ⟨_,am⟩
  have df : |x.t - y.t| ≤ L i := by simpa using h i _ pm.ne'
  have bt : y.t ∈ Set.Ico (-(A i + L i)) (A i + L i + 1) := by
    rw [abs_le] at lt df
    exact ⟨by linarith, by linarith⟩
  have rx : x.R ≤ y.R * Real.exp (L i) := by
    rw [TimeType.R, TimeType.R, ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp df).2]
  have ra := le_of_abs_le ((k i).depth (.inr x))
  have rp : p i (x/y) ≤ D i := by
    apply le_of_abs_le
    simpa [D] using (hd.decay i).bound.abs_le (x/y)
  change _ ≤ (c i • Pole.band (-(A i + L i)) (A i + L i + 1)).thick y
  rw [Profile.thick, Pole.thick, Pole.thick, Pole.smul_apply, Pole.band_inr,
    _root_.ite_eq_left bt,mul_one,← mul_add]
  unfold c
  rw [← mul_assoc]
  exact mul_le_mul rx (add_le_add rp ra) (add_nonneg pm.le am.le)
    (mul_nonneg y.R_pos.le (Real.exp_nonneg _))

end Marker
end P4.Time
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
