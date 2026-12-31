module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Zone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Tune
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Triangle independence at distinct reductions

Use prefix envelopes to bound each site's triangle. The first page's
specializations are independent by strip MDS; pass this as pairwise
strip disjointness against all sums-by-others.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open ArithmeticGeometry.Langlands Langlands
open Axis First _root_.NumberField
open scoped Langlands.Ac

open Mixed
variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

lemma pair_sup {L N : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice N] [Ranked N] [CutOK N] {D : ScorePair L N}
    {ι : Type} {s : Finset ι} {x : ι → L} {y : ι → N}
    (pair : ∀ i ∈ s, D.cut (x i) (y i)) :
    D.cut (s.sup x) (s.sup y) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using D.bot
  | insert i s _ ih =>
    simp only [Finset.forall_mem_insert] at pair
    simpa using pair.1.sup (ih pair.2)

private lemma transpose {L : Type} [CompleteLattice L] [Ranked L]
    {ι κ : Type} {s : Finset ι} {t : Finset κ}
    {f : ι → L} {x : κ → ι → L}
    (big : s.SupIndep f) (small : ∀ i ∈ s, t.SupIndep (x · i))
    (le : ∀ j ∈ t, ∀ i ∈ s, x j i ≤ f i) :
    t.SupIndep (fun j => s.sup (x j)) := by
  intro u hu j hj nj
  rw [disjoint_iff,Finset.sup_comm, big.inf_sup_sup (le j hj)
    (fun _ m => Finset.sup_le fun _ n => le _ (hu n) _ m)]
  exact bot_unique (Finset.sup_le fun i m => (small i m hu hj nj).eq_bot.le)

private lemma sp_sup {ι : Type} {s : Finset ι} {x : ι → Cut M W a F}
    (r : Glass τ F) (ind : s.SupIndep (fun i => r.sp (x i))) :
    r.sp (s.sup x) = s.sup fun i => r.sp (x i) := by
  apply Eq.symm
  apply eq_of_le_of_rk_ge (Finset.sup_le fun _ m => r.mono (Finset.le_sup m))
  have bound := s.rk_sup_sub_le x
  simp [rk_bot] at bound
  rw [ind.rk_sup rk_bot]
  simp_rw [r.rk_sp]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr r.le)

lemma frac_eq (A : Shape) (i : ℕ) (x : ℝ) :
    A.frac i x * A i = max 0 (min (A i:ℝ) x) := by
  have h := A.cast_pos i
  rw [Shape.frac,max_mul_of_nonneg _ _ h.le,min_mul_of_nonneg _ _ h.le,one_mul,
    zero_mul,div_mul_cancel₀ _ h.ne']

variable [Issued M] {p : Site} {i : Fin g} {u t : ℝ}

lemma mound_strip (ha : Pos a) (hp : p.Over F) (hu : 0 < u)
    (fit : Fits W F I h) (cap : u*t ≤ h) :
    mound M W a c I i p u t ≤ strip M W a c I h i p.apple (max 0 (min (a i) t)) := by
  apply pit_le.mpr
  intro y d w hw e
  rw [single_dotProduct] at e
  have yi : y i ≤ t := by nlinarith
  have wh : w ≤ h := by nlinarith [d.pos i]
  refine (tile_base le_rfl wh).trans (tile_mono (flag_over (Apple.over_site.mpr hp)) fit ?_
    (notch_le (max_le (ha i).le (min_le_left ..))))
  intro j
  by_cases ji : j = i
  · rw [ji,notch,Function.update_self]; exact le_max_of_le_right (le_min (d.le i) yi)
  · simpa [notch,ji] using d.le j

variable [ScoutTheory] [BoxBranchAPI]
variable {A : Shape} {s : Finset Site} {d : Site → ℝ}

private lemma separate (r : Glass τ F) (hr : Clear r.toPort)
    (fit : ∀ p ∈ s, Tri.Fits F A W.w I i p u (d p))
    (sep : (s : Set Site).Pairwise (fun p q => Site.dist r.place p q = 1))
    (sum : ∑ p ∈ s, A.frac i (d p) ≤ 1) :
    s.SupIndep fun p => r.sp (hill M W (A.vec g) F I i p u (d p)) := by
  let a := A.vec g
  let h := ceiling W I
  let y (p) := max 0 (min (a i) (d p))
  let x (p) (c : F.G) := mound M W a c I i p u (d p)
  let f (c : F.G) := rect M W a c I h
  have bound p (m : p ∈ s) (c : F.G) :
      x p c ≤ strip M W a c I h i p.apple (y p) :=
    mound_strip A.vpos (fit p m).over (fit p m).pos ceiling_fit (below_ceiling (fit p m))
  have le p (m : p ∈ s) c : x p c ≤ f c := (bound p m c).trans strip_le
  have sy : ∑ p : s, y p.val ≤ a i := by
    rw [← Finset.attach_eq_univ,Finset.sum_attach]
    have eq p : y p = A.frac i (d p) * a i := (frac_eq ..).symm
    simp_rw [eq]
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (A.vpos i).le sum
  have small (c : F.G) : s.SupIndep fun p => r.sp (x p c) := by
    have ind := sp_indep (M:=M) (W:=W) (c:=c) (I:=I) (i:=i)
      (p:=fun p : s => p.val.apple) (d:=fun p => y p.val) r A.vpos
      (fun p => Apple.over_site.mpr (fit p p.property).over)
      (fun {p q} n => by
        dsimp; rw [Apple.dist_site]; exact sep p.property q.property (fun h => n (Subtype.ext h)))
      (fun _ => le_max_left ..) sy ceiling_fit
    intro t ts p hp n
    refine (ind ⟨p,hp⟩).mono (r.mono (bound p hp c))
      (Finset.sup_le fun q m => (r.mono (bound q (ts m) c)).trans
        (le_iSup₂_of_le ⟨q,ts m⟩ ?_ le_rfl))
    exact fun e => n ((show q = p from Subtype.ext_iff.mp e) ▸ m)
  refine (transpose (x:=fun p c => r.sp (x p c)) (ceiling_bundle.sp_indep r hr)
    (fun c _ => small c) (fun p m c _ => r.mono (le p m c))).mono ?_
  intro p m
  rw [hill, ← Finset.sup_univ_eq_iSup]
  exact (ceiling_bundle.sp_sup r hr (fun c _ => le p m c)).le

namespace Station.Scene

variable {B : Base} [B.R.Full] [B.R.Grouping] [Win.RoomAPI] {k : ℕ}
variable {S : Station B M k W (A.vec g)}
variable {D : ScorePair (Cut M W (A.vec g) F) S.X.Cut}

lemma independence (ss : Scene S D) (good : Palettes.Good B.pal Set.univ) (e : F ≤ τ.K k)
    (v : FinPlace F) (hr : v.ramIdx ℚ = 1) {l h} (lh : l ≤ h)
    (fit : ∀ p ∈ s, Tri.Fits F A W.w I i p u (d p))
    (sep : (s : Set Site).Pairwise (fun p q => Site.dist v p q = 1))
    (sum : ∑ p ∈ s, A.frac i (d p) ≤ 1) :
    s.SupIndep fun p => Tri.sp B S.toHub F v l h (S.tri I i p u (d p)) := by
  intro t ts p hp n
  let x p := hill M W (A.vec g) F I i p u (d p)
  let y p := S.tri I i p u (d p)
  have pair p (m : p ∈ s) : D.cut (x p) (y p) :=
    ss.triangle (fit p m).over (fit p m).pos.le
  have all : D.cut (t.sup x) (t.sup y) := pair_sup fun p m => pair p (ts m)
  have left (r : Glass τ F) (eq : r.place = v) :
      r.sp (x p) ⊓ r.sp (t.sup x) = ⊥ := by
    subst v
    have ind : s.SupIndep fun p => r.sp (x p) := separate r hr fit sep sum
    rw [sp_sup r (ind.subset ts)]
    exact (ind ts hp n).eq_bot
  refine (disjoint_iff.mpr (ss.apart good e v (pair p hp) all lh left)).mono_right
    (Finset.sup_le fun q m => ?_)
  let := good.spec trivial v
  exact ((B.pal F).spec v).sp_mono l h S.X (Finset.le_sup (f:=y) m)

end Station.Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-! ### Setup for multilateral crops -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First
open scoped Ac

variable {g : ℕ}

structure Picnic (W : Width g) (F : GField) where
  A : Shape
  J : Box 0.54
  s : Finset ℕ
  point : ℕ → Site
  k : ℝ
  d : ℕ → ℝ
  fin : A.Finite g
  pos : 0 < k
  axes (i) : i ∈ s → i < g ∧ Tri.Fits F A W.w J.band i (point i) k (d i)
  broad : Tri.Broad A W.w J s point k d

namespace Picnic
variable {τ : PlaceTower} {F : GField} {W : Width g}
variable {M : Press g τ} (p : Picnic W F)

abbrev a := p.A.vec g
abbrev I := p.J.band
abbrev index (i : p.s) : Fin g := ⟨i,(p.axes _ i.prop).1⟩

lemma over_point (i : p.s) : (p.point i).Over F := (p.axes _ i.prop).2.over

def mark (i : Fin g) :=
  if i.val ∈ p.s then (p.point i).apple else Apple.origin

lemma mark_at (i : p.s) : p.mark (p.index i) = (p.point i).apple := ite_eq_left i.prop

lemma over : Over F p.mark := by
  intro i
  rw [mark]
  split
  · exact Apple.over_site.mpr (p.over_point ⟨i,by assumption⟩)
  · exact Apple.over_origin

lemma classic : Classic p.mark := by
  intro i
  rw [mark]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨.origin,rfl⟩

def overage := ∑ i ∈ p.s, Tri.overhead p.A i (p.point i)

lemma sum_active (f : Fin g → ℝ) (off : ∀ i, i.val ∉ p.s → f i = 0) :
    ∑ i, f i = ∑ i : p.s, f (p.index i) := by
  symm
  apply Fintype.sum_of_injective p.index
  · exact fun _ _ h => Subtype.ext (congrArg Fin.val h)
  · exact fun i n => off i fun m => n ⟨⟨_,m⟩, rfl⟩
  · intro; rfl

lemma overhead_le : overhead p.mark p.a ≤ p.overage := by
  rw [overhead,total,p.sum_active, overage,← Finset.sum_attach p.s]
  · rw [Finset.attach_eq_univ]
    apply Finset.sum_le_sum
    intro i _
    rw [p.mark_at,flux,entropy_self,Apple.height_site,omitOrigin]
    split
    · exact overhead_nn
    · apply le_of_eq; rw [Tri.overhead,mul_add,mul_one];rfl
  · intro i n
    rw [mark,ite_eq_right n,flux_origin]

lemma nn : 0 ≤ p.overage :=
  Finset.sum_nonneg fun _ _ => overhead_nn

def ages := insert p.J.age (p.s.image fun i => p.k * p.d i)

lemma age_mem : p.J.age ∈ p.ages := Finset.mem_insert_self ..

def cap := p.ages.max' ⟨_,p.age_mem⟩

lemma cap_age : p.J.age ≤ p.cap := Finset.le_max' _ _ p.age_mem

lemma cap_i (i : p.s) : p.k * p.d i ≤ p.cap :=
  Finset.le_max' p.ages _ (by
    simp only [ages,Finset.mem_insert, Finset.mem_image]
    exact .inr ⟨_,i.prop,rfl⟩)

lemma cap_pos : 0 < p.cap := p.J.pos.trans_le p.cap_age

lemma cap_lt : p.cap * p.I.len + p.overage < W.w := by
  have mem : p.cap ∈ p.ages := Finset.max'_mem _ _
  simp only [ages,Finset.mem_insert,Finset.mem_image] at mem
  rcases mem with eq | ⟨i,m,eq⟩
  · rw [eq]; exact p.broad.1
  · rw [← eq]; exact p.broad.2 i m

lemma capacity : p.cap ≤ ceiling W p.I :=
  (le_div_iff₀ p.I.len_pos).mpr
    ((le_add_of_nonneg_right p.nn).trans p.cap_lt.le)

include p in
lemma wide : 0 < W.w :=
  (add_pos_of_pos_of_nonneg (mul_pos p.cap_pos p.I.len_pos) p.nn).trans p.cap_lt

lemma fit : Fits W F p.I p.cap := ceiling_fit.mono p.capacity

lemma room : Room W F p.I p.a p.mark p.cap := by
  have d : (1 : ℝ) ≤ F.d := by exact_mod_cast F.d_pos
  have l : p.cap * p.I.len < W.w - overhead p.mark p.a :=
    lt_sub_iff_add_lt.mpr ((add_le_add le_rfl p.overhead_le).trans_lt p.cap_lt)
  exact l.trans_le (le_mul_of_one_le_right
    ((mul_pos p.cap_pos p.I.len_pos).trans l).le d)


def pitch (i : p.s) : Vec g := Pi.single (p.index i) p.k

lemma pitch_nn (i : p.s) : 0 ≤ p.pitch i := Pi.single_nonneg.mpr p.pos.le

def roof (M : Press g τ) (c : F.G) (i : p.s) :=
  pit M W p.a c p.I p.mark (p.pitch i) (p.k * p.d i)

/-- Crop at first page, age u. -/
def patch (M : Press g τ) (c : F.G) (u : ℝ) :=
  rect M W p.a c p.I u ⊓ ⨅ i, p.roof M c i

variable [Issued M] {c : F.G}

private lemma change_marker (i : p.s) {P Q : Mark g} (hp : Over F P) (hq : Over F Q)
    (eq : P (p.index i) = Q (p.index i)) :
    pit M W p.a c p.I P (p.pitch i) (p.k*p.d i) ≤
      pit M W p.a c p.I Q (p.pitch i) (p.k*p.d i) := by
  apply pit_le.mpr
  intro y dy u hu lt
  let z := notch p.a (p.index i) (y (p.index i))
  have dz : Depth p.a z :=
    ⟨notch_pos p.A.vpos (dy.pos _), notch_le (dy.le _)⟩
  have le : y ≤ z := by
    intro j
    by_cases h : j = p.index i
    · simp [z,notch,h]
    · simpa [z,notch,h] using dy.le j

  rw [pitch,single_dotProduct] at lt
  have uc : u ≤ p.cap := lt.le.trans
    ((sub_le_self _ (mul_pos p.pos (dy.pos _)).le).trans (p.cap_i i))
  refine (tile_compare hp hq (p.fit.mono uc) le dz.le ?_).trans (tile_le_pit dz hu ?_)
  · intro j n
    have : j ≠ p.index i := by rintro rfl; exact n eq
    simp [z,notch,this]
  · simpa [pitch,single_dotProduct,z,notch] using lt

lemma roof_eq (i : p.s) :
    p.roof M c i =
    mound M W p.a c p.I (p.index i) (p.point i) p.k (p.d i) := by
  have hp := flag_over (i:=p.index i) (Apple.over_site.mpr (p.over_point i))
  exact le_antisymm (p.change_marker i p.over hp (by simp [flag,p.mark_at]))
    (p.change_marker i hp p.over (by simp [flag,p.mark_at]))

end Picnic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
