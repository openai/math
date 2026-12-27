module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.TrioExact

/-!
# Liability additivity over a PID
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Module
open Function (Injective Surjective Bijective)
variable {R : Type} [CommRing R]

namespace Pay

variable {A B C D E F : Type}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
  {i : D →ₗ[R] E} {j : E →ₗ[R] F}


lemma cost_zero [Subsingleton A] : cost R A = 0 :=
  funext fun _ => by simp [cost,width_subsingleton]

variable [IsDomain R] [IsPrincipalIdealRing R]

lemma cost_ranges (hb : Short R B) (hg : Function.Exact f g) :
    cost R B = cost R f.range + cost R g.range := by
  refine cost_exact hb f.range.subtype_injective
    (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict g)) ?_
  intro x
  rw [Subtype.ext_iff]
  exact (hg x).trans
    ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨⟨y,hy⟩,rfl⟩; exact hy⟩

lemma cost_six
    (hb : Short R B) (hc : Short R C) (hd : Short R D) (he : Short R E)
    (hf : Injective f)
    (hg : Function.Exact f g) (hh : Function.Exact g h)
    (hi : Function.Exact h i) (hj : Function.Exact i j)
    (hs : Surjective j) :
    cost R B - cost R E = cost R A - cost R D + (cost R C - cost R F) := by
  rw [cost_ranges hb hg, cost_ranges he hj, cost_ranges hc hh, cost_ranges hd hi,
    cost_congr (LinearEquiv.ofInjective f hf), cost_congr
      (LinearEquiv.ofBijective j.range.subtype
        ⟨j.range.subtype_injective, fun x => ⟨⟨x,hs x⟩,rfl⟩⟩)]
  abel

open Submodule

lemma cost_six_mod
    (U : Submodule R A) (V : Submodule R B) (W : Submodule R C)
    (hb : Short R (B ⧸ V)) (hc : Short R (C ⧸ W)) (hd : Short R D) (he : Short R E)
    (hg : Function.Exact f g) (hh : Function.Exact g h)
    (hi : Function.Exact h i) (hj : Function.Exact i j)
    (hs : Surjective j)
    (hu : U = V.comap f) (hw : W = V.map g) :
    cost R (B ⧸ V) - cost R E =
      cost R (A ⧸ U) - cost R D + (cost R (C ⧸ W) - cost R F) := by
  let k := U.mapQ V f hu.le
  let l := V.mapQ W g (map_le_iff_le_comap.mp hw.ge)
  let m := W.liftQ h (by rw [hw]; rintro _ ⟨x,_,rfl⟩; exact hh.apply_apply_eq_zero x)
  refine cost_six (f := k) (g := l) (h := m) hb hc hd he ?_ ?_ ?_ ?_ hj hs
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    intro hx
    apply (Quotient.mk_eq_zero _).mpr
    rw [hu]
    exact (Quotient.mk_eq_zero V).mp hx
  · intro x
    constructor
    · obtain ⟨x,rfl⟩ := V.mkQ_surjective x
      intro hx
      have hy : g x ∈ W := (Quotient.mk_eq_zero _).mp hx
      rw [hw] at hy
      obtain ⟨z,hz,hzx⟩ := hy
      obtain ⟨a,ha⟩ := (hg (x-z)).mp (by rw [map_sub,hzx,sub_self])
      refine ⟨U.mkQ a,?_⟩
      change V.mkQ (f a) = _
      rw [ha,map_sub,show V.mkQ z = 0 from (Quotient.mk_eq_zero _).mpr hz,sub_zero]
    · rintro ⟨a,rfl⟩
      obtain ⟨a,rfl⟩ := U.mkQ_surjective a
      change W.mkQ (g (f a)) = 0
      rw [hg.apply_apply_eq_zero,map_zero]
  · intro x
    constructor
    · obtain ⟨x,rfl⟩ := W.mkQ_surjective x
      intro hx
      obtain ⟨y,rfl⟩ := (hh x).mp hx
      exact ⟨V.mkQ y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := V.mkQ_surjective y
      exact hh.apply_apply_eq_zero y
  · intro x
    rw [hi x]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨W.mkQ y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := W.mkQ_surjective y
      exact ⟨y,rfl⟩

lemma cost_six_image
    (U : Submodule R A)
    (hb : Short R (B ⧸ U.map f)) (hc : Short R C) (hd : Short R D) (he : Short R E)
    (hf : Injective f) (hg : Function.Exact f g) (hh : Function.Exact g h)
    (hi : Function.Exact h i) (hj : Function.Exact i j) (hs : Surjective j) :
    cost R (B ⧸ U.map f) - cost R E =
      cost R (A ⧸ U) - cost R D + (cost R C - cost R F) := by
  rw [← cost_congr (quotEquivOfEqBot (⊥ : Submodule R C) rfl)]
  apply cost_six_mod _ _ _ hb (hc.congr (quotEquivOfEqBot _ rfl).symm) hd he hg hh hi hj hs
  · ext x
    exact ⟨fun hx => ⟨x,hx,rfl⟩, by rintro ⟨y,hy,e⟩; exact hf e ▸ hy⟩
  · symm
    apply eq_bot_iff.mpr
    rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
    exact hg.apply_apply_eq_zero x

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma bands_exact (a : ι → A) (c : κ → C) (b : ι ⊕ κ → B)
    (hf : Injective f) (hg : ∀ x, g (f x) = 0)
    (ha : ∀ i, f (a i) = b (.inl i)) (hc : ∀ i, g (b (.inr i)) = c i)
    (hi : Injective (band R c)) :
    (band R a).range = (band R b).range.comap f ∧
    (band R c).range = (band R b).range.map g := by
  let d := b ∘ Sum.inr
  have e (r) : band R b r =
      f (band R a (r ∘ Sum.inl)) + band R d (r ∘ Sum.inr) := by
    simp only [band_apply,Fintype.sum_sum_type,map_sum,map_smul,ha,Function.comp_apply,d]
  have k (r) : g (band R b r) = band R c (r ∘ Sum.inr) := by
    rw [e,map_add,hg,zero_add,map_band d g c hc]
  constructor
  · ext x
    constructor
    · rintro ⟨r,rfl⟩
      refine ⟨Sum.elim r 0,?_⟩
      rw [e,show Sum.elim r (0 : κ → R) ∘ Sum.inr = 0 from rfl,map_zero,add_zero]
      rfl
    · rintro ⟨r,hr⟩
      have hz : r ∘ Sum.inr = 0 := hi (by rw [map_zero, ← k, hr,hg])
      rw [e,hz,map_zero,add_zero] at hr
      exact ⟨_,hf hr⟩
  · ext x
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨_, ⟨Sum.elim 0 r,rfl⟩, k _⟩
    · rintro ⟨_,⟨r,rfl⟩,rfl⟩
      exact ⟨_, (k r).symm⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma band_image (a : ι → A) (b : ι → B)
    (h : ∀ i, f (a i) = b i) :
    (band R a).range.map f = (band R b).range := by
  rw [← LinearMap.range_comp]
  exact congrArg _ (LinearMap.ext (map_band a f b h))

lemma cost_rest_scale (b c : ι → B) (w : ι → R)
    (heq : ∀ i, c i = w i • b i) (hw : ∀ i, w i ≠ 0)
    (hb : Injective (band R b)) (hs : Short R (Rest R b)) :
    Short R (Rest R c) ∧
    cost R (Rest R c) = bill (∏ i, w i) + cost R (Rest R b) := by
  classical
  let t : (ι → R) →ₗ[R] (ι → R) := LinearMap.mulLeft R w
  have ht (x) : band R b (t x) = band R c x := by
    simp only [band_apply,t,LinearMap.mulLeft_apply,Pi.mul_apply,heq,smul_smul]
    congr 1
    ext
    rw [mul_comm]
  have hd : t.det = ∏ i, w i := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun R ι), ← Matrix.det_diagonal]
    congr 1
    ext
    simp [t,Matrix.diagonal_apply,Pi.single_apply]
  have hl : (band R c).range ≤ (band R b).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,ht x⟩
  let k := t.range.mapQ (band R c).range (band R b) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(ht x).symm⟩)
  let g := (band R c).range.mapQ (band R b).range .id hl
  have hp := pays_det t (by rw [hd]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hw i))
  rw [← hd, ← hp.cost_eq]
  refine (fun hk hg he => ?_ : Injective k → Surjective g → Function.Exact k g → _) ?_ ?_ ?_
  · have hc := Short.of_exact hk hg he hp.short hs
    exact ⟨hc,cost_exact hc hk hg he⟩
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := t.range.mkQ_surjective x
    intro hx
    obtain ⟨y,hy⟩ : ∃ y, band R c y = band R b x :=
      (Quotient.mk_eq_zero _).mp hx
    exact (Quotient.mk_eq_zero _).mpr ⟨_,hb ((ht y).trans hy)⟩
  · intro x
    obtain ⟨x,rfl⟩ := (band R b).range.mkQ_surjective x
    exact ⟨(band R c).range.mkQ x,rfl⟩
  · intro x
    constructor
    · obtain ⟨x,rfl⟩ := (band R c).range.mkQ_surjective x
      intro hx
      obtain ⟨y,rfl⟩ : x ∈ (band R b).range := (Quotient.mk_eq_zero _).mp hx
      exact ⟨t.range.mkQ y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := t.range.mkQ_surjective y
      exact (Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩

end Pay

namespace Trio.Ses
variable {A B C : Trio R} {f : Hom A B} {g : Hom B C}

lemma mono (h : Ses f g) (hc : Subsingleton C.H0) : Injective f.h1 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (h.exact_δ01_h1 x).mp hx
  rw [Subsingleton.elim y 0,map_zero]

lemma epi (h : Ses f g) (ha : Subsingleton A.H2) : Surjective g.h1 :=
  fun x => (h.exact_h1_δ12 x).mp (Subsingleton.elim ..)

end Trio.Ses

namespace Trio
open Pay
variable {A B : Trio R} {f : Hom A B}

/-- Liability condition for a morphism (cone of given divisor). -/
def Owes (f : Hom A B) (j : R) : Prop :=
  ∃ (C : Trio R) (g : Hom B C), Ses f g ∧
    Subsingleton C.H0 ∧ Subsingleton C.H2 ∧ Pays j C.H1

variable [IsDomain R] [IsPrincipalIdealRing R] {ι : Type} [Fintype ι]

lemma Owes.due {j} (h : Owes f j)
    (u : ι → A.H1) (z : ι → B.H1) (huz : ∀ i, f.h1 (u i) = z i)
    (hz : Short R (Rest R z)) (ha : Short R A.H2) (hb : Short R B.H2) :
    cost R (Rest R z) - cost R B.H2 = cost R (Rest R u) - cost R A.H2 + bill j := by
  obtain ⟨Q,g,hs,hq,hq',hp⟩ := h
  have m := band_image u z huz
  have hr : Short R (B.H1 ⧸ (band R u).range.map f.h1) := by
    rw [m]
    exact hz
  have e := cost_six_image _ hr hp.short ha hb (hs.mono hq)
    hs.exact_h1 hs.exact_h1_δ12 hs.exact_δ12_h2 hs.exact_h2 hs.surj_h2
  rw [m,hp.cost_eq, cost_zero (A := Q.H2), sub_zero] at e
  exact e

lemma Owes.divided {j k} (h : Owes f j)
    (u : ι → A.H1) (v : ι → B.H1) (r : ι → R)
    (hd : ∀ i, f.h1 (u i) = r i • v i)
    (hj : j = (∏ i, r i)*k)
    (hi : Injective (band R v)) (hv : Short R (Rest R v))
    (ha : Short R A.H2) (hb : Short R B.H2) :
    cost R (Rest R v) - cost R B.H2 = cost R (Rest R u) - cost R A.H2 + bill k := by
  have hn : j ≠ 0 := by obtain ⟨_,_,_,_,_,hp⟩ := h; exact hp.ne
  rw [hj, mul_ne_zero_iff] at hn
  let c := f.h1 ∘ u
  obtain ⟨hc,hcv⟩ := cost_rest_scale v c r hd
    (fun i => Finset.prod_ne_zero_iff.mp hn.1 i (Finset.mem_univ _)) hi hv
  have e := h.due u c (fun _ => rfl) hc ha hb
  rw [hj,bill_mul hn.1 hn.2, hcv, add_sub_assoc, add_left_comm (_ - _)] at e
  exact add_left_cancel e

end Trio

open Common.Hodge Module Pay
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}

namespace Tray
variable {A B C : Tray D}

/-- Morphism between trays, with compatibility required only in H¹. -/
structure Hom (A B : Tray D) where
  disc : Trio.Hom A.disc B.disc
  bot : Trio.Hom A.bot B.bot
  top : Trio.Hom A.top B.top
  low (x) : B.low.h1 (disc.h1 x) = bot.h1 (A.low.h1 x)
  high (x) : B.high.h1 (disc.h1 x) = top.h1 (A.high.h1 x)

def mkHom (A B : Tray D)
    (f : Trio.Hom A.disc B.disc)
    (g : Trio.Hom A.bot B.bot)
    (h : Trio.Hom A.top B.top)
    (lo : B.low.comp (υ := D.bot.toRingHom) f = g.comp A.low)
    (hi : B.high.comp (υ := D.top.toRingHom) f = h.comp A.high) : A.Hom B where
  disc := f
  bot := g
  top := h
  low x := by
    simpa only [Trio.Map.comp_h1] using congrArg (fun u => u.h1 x) lo
  high x := by
    simpa only [Trio.Map.comp_h1] using congrArg (fun u => u.h1 x) hi

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma due_seq
    (f : Trio.Hom A.disc B.disc) (g : Trio.Hom B.disc C.disc) (hs : Trio.Ses f g)
    (u : ι → A.disc.H1) (z : ι ⊕ κ → B.disc.H1) (v : κ → C.disc.H1)
    (hf : ∀ i, f.h1 (u i) = z (.inl i)) (hg : ∀ i, g.h1 (z (.inr i)) = v i)
    (hu : A.Covered u) (hz : B.Covered z) (hv : C.Covered v) :
    B.due z = A.due u + C.due v := by
  obtain ⟨hk,hl⟩ := bands_exact u v z (hs.mono hv.empty)
    hs.exact_h1.apply_apply_eq_zero hf hg hv.indep
  exact cost_six_mod _ _ _ hz.short hv.short hu.shortTwo hz.shortTwo
    hs.exact_h1 hs.exact_h1_δ12 hs.exact_δ12_h2 hs.exact_h2 hs.surj_h2 hk hl

/-- Additivity of price difference in compatible frames. -/
lemma gap_seq (ha : A.Ready) (hb : B.Ready) (hc : C.Ready)
    (f : A.Hom B) (g : B.Hom C) (hs : Trio.Ses f.disc g.disc)
    {a : Basis ι K A.bot.H1} {z : Basis (ι ⊕ κ) K B.bot.H1} {c : Basis κ K C.bot.H1}
    {a' : Basis ι K A.top.H1} {z' : Basis (ι ⊕ κ) K B.top.H1} {c' : Basis κ K C.top.H1}
    (hx : Interlude f.bot.h1 g.bot.h1 a c z)
    (hy : Interlude f.top.h1 g.top.h1 a' c' z') :
    B.gap z z' = A.gap a a' + C.gap c c' := by
  obtain ⟨u,hu,hu'⟩ := ha.columns a a'
  obtain ⟨w,hw,hw'⟩ := hb.columns (fun i => z (.inr i)) (fun i => z' (.inr i))
  let t := Sum.elim (f.disc.h1 ∘ u) w
  let v := g.disc.h1 ∘ w
  have ht (i) : B.low.h1 (t i) = z i := by
    rcases i with i|i
    · exact (f.low _).trans (by rw [hu,hx.left])
    · exact hw i
  have ht' (i) : B.high.h1 (t i) = z' i := by
    rcases i with i|i
    · exact (f.high _).trans (by rw [hu',hy.left])
    · exact hw' i
  have hv (i) : C.low.h1 (v i) = c i := (g.low _).trans (by rw [hw,hx.right])
  have hv' (i) : C.high.h1 (v i) = c' i := (g.high _).trans (by rw [hw',hy.right])
  refine (hb.settles t z z' ht ht').eq_of
    ((ha.settles u a a' hu hu').add (hc.settles v c c' hv hv')) ?_
  exact due_seq _ _ hs u t v (fun _ => rfl) (fun _ => rfl)
    (ha.covered _ _ hu') (hb.covered _ _ ht') (hc.covered _ _ hv')

abbrev Hom.Owes (f : A.Hom B) (j : D.R) := Trio.Owes f.disc j

variable {f : A.Hom B}

/-- Change of price difference is the cost of the arrow
in matched frames. -/
lemma gap_arrow (ha : A.Ready) (hb : B.Ready)
    {a : Basis ι K A.bot.H1} {z : Basis ι K B.bot.H1}
    {a' : Basis ι K A.top.H1} {z' : Basis ι K B.top.H1}
    (hx : ∀ i, f.bot.h1 (a i) = z i) (hy : ∀ i, f.top.h1 (a' i) = z' i)
    {j : D.R} (h : f.Owes j) (hj : D.Away j) :
    B.gap z z' = A.gap a a' + D.diff j := by
  obtain ⟨u,hu,hu'⟩ := ha.columns a a'
  let v := f.disc.h1 ∘ u
  have hv (i) : B.low.h1 (v i) = z i := (f.low _).trans (by rw [hu,hx])
  have hv' (i) : B.high.h1 (v i) = z' i := (f.high _).trans (by rw [hu',hy])
  refine (hb.settles v z z' hv hv').eq_of
    ((ha.settles u a a' hu hu').add (ColumnDisc.settles_bill hj)) ?_
  have Hv := hb.covered _ _ hv'
  exact h.due u v (fun _ => rfl) Hv.short (ha.covered _ _ hu').shortTwo Hv.shortTwo

/-- Divided variant. For lift columns `u` in the source, let `v` be
the images after division by `r` componentwise. The frames at bottom
must correspond to `u` and `v`. The frames at top still match
without division. Assume the liability of `f` is `j`, and `j`
is away from the endpoints after dividing by the product of the `r`s. -/
lemma gap_divided (ha : A.Ready) (hb : B.Ready)
    {a : Basis ι K A.bot.H1} {z : Basis ι K B.bot.H1}
    {a' : Basis ι K A.top.H1} {z' : Basis ι K B.top.H1}
    (u : ι → A.disc.H1) (v : ι → B.disc.H1) (r : ι → D.R)
    (hu : ∀ i, A.low.h1 (u i) = a i) (hu' : ∀ i, A.high.h1 (u i) = a' i)
    (hv : ∀ i, B.low.h1 (v i) = z i)
    (hd : ∀ i, f.disc.h1 (u i) = r i • v i)
    (hy : ∀ i, f.top.h1 (a' i) = z' i)
    (hr : ∀ i, D.top (r i) ≠ 0)
    {j j₀ : D.R} (h : f.Owes j) (hj : j = (∏ i, r i)*j₀) (hj₀ : D.Away j₀) :
    B.gap z z' = A.gap a a' + pitch p (D.bot j₀) - pitch p (D.top j) := by
  have hz (i) : z' i = D.top (r i) • B.high.h1 (v i) := by
    rw [← hy, ← hu', ← f.high, hd, LinearMap.map_smulₛₗ]; rfl
  let y := z'.unitsSMul (fun i => (Units.mk0 _ (hr i))⁻¹)
  have hv' (i) : B.high.h1 (v i) = y i := by
    rw [Basis.unitsSMul_apply, hz, Units.smul_def, Units.val_inv_eq_inv_val,
      Units.val_mk0,inv_smul_smul₀ (hr i)]
  have Hv := hb.covered v y hv'
  have due : B.due v = A.due u + bill j₀ :=
    h.divided u v r hd hj Hv.indep Hv.short (ha.covered _ _ hu').shortTwo Hv.shortTwo

  have e := (hb.settles v z y hv hv').eq_of
    ((ha.settles u a a' hu hu').add (ColumnDisc.settles_bill hj₀)) due
  rw [← hb.change z y z z', weigh_self,
    weigh_smul p y z' (fun i => D.top (r i)) hr (fun i => by rw [hz,hv']),
    e,ColumnDisc.diff,hj,map_mul,map_prod,
    pitch_mul p (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i)) hj₀.2,
    pitch_prod p (fun i _ => hr i)]
  ring

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
