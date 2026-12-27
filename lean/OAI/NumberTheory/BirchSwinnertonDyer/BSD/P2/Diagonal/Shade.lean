module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Desk.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

namespace Duet
open Duo

variable {ι : Type*} [Fintype ι] {W : Wire C} {P : ι → Pencil} {a : ℚ}
variable (D : Duet P a W)

private lemma toll {δ : ℝ} (k : ∀ i, Light (P i) a δ) :
    Sheet.Cost (D.op (fun i => k i))
      (∑ i, ((k i).val.snd.fee + (k i).val.fst.fee)) :=
  Sheet.Cost.cross fun i _ => (D.duo i).cost _

/-- Kernel of diagonal restriction to thickness δ. -/
def shade (δ : ℝ) (p : Pole) : Subobject (W.obj p) :=
  ⨅ k : ∀ i, Light (P i) a δ, kernelSubobject (D.toll k p).restrict

variable {p q : Pole} {δ : ℝ}

lemma le_shade {U : Subobject (W.obj p)} :
    U ≤ D.shade δ p ↔
      ∀ x ∈ U, cross.Killed (D.light δ) Finset.univ (W.emb p x) := by
  rw [shade, le_iInf_iff]
  simp_rw [FM.le_iff, mem_kernelSubobject]
  have iff (k : ∀ i, Light (P i) a δ) (x) :
      ap (D.toll k p).restrict x = 0 ↔ D.op (fun i => k i) (W.emb p x) = 0 := by
    rw [← W.emb_inj, Sheet.emb_ap_restrict, map_zero]
  exact ⟨fun h x hx k => (iff k x).mp (h k hx),
    fun h k x hx => (iff k x).mpr (h x hx k)⟩

lemma shade_pull (h : p ≤ q) :
    (D.shade δ q).pull (W.incl h) = D.shade δ p := by
  apply eq_of_forall_le_iff
  intro U
  rw [← Subobject.push_le_iff_le_pull, le_shade, le_shade]
  constructor
  · intro t x hx
    rw [← W.emb_incl h x]
    exact t _ ((mem_push ..).mpr ⟨_,hx,rfl⟩)
  · intro t y hy
    obtain ⟨x,hx,rfl⟩ := (mem_push ..).mp hy
    rw [W.emb_incl]
    exact t x hx

variable {η : ℝ} {s : Window a η}

/-- Rank bound on the diagonal quotient, normalized against the sample. -/
lemma shade_bound {Z : ι → ℚ}
    (ready : ∀ i, (D.duo i).Ready s)
    (ha : 0 < a) (hl : W.HasLengths (((a:ℝ)^Fintype.card ι)^2))
    (hη : η < 1) (hz : ∀ i, 0 ≤ Z i) (hp : 0 ≤ p.width)
    {c : ℝ} (hc : (1-η)*(s.a:ℝ)^Fintype.card ι ≤ c)
    (U : Subobject (W.obj p))
    (past : ∀ x ∈ U, ∀ i, (D.duo i).Past (Z i+s.a) (W.emb p x)) :
    dirDist U (D.shade s.δ p) ≤ c * rankBound (fun i => Z i) p.width η := by
  let B := board ready Z
  have cover : U ⊓ B.null p ≤ D.shade s.δ p := by
    apply D.le_shade.mpr
    intro x hx
    obtain ⟨hx,hk⟩ := (FM.mem_inf ..).mp hx
    exact B.detects (past x hx) ((B.mem_null ..).mp hk)
  calc
    _ ≤ dirDist U (U ⊓ B.null p) := dirDist_mono le_rfl cover
    _ = dirDist U (B.null p) := dirDist_inf_of_le _ le_rfl
    _ ≤ _ := (dirDist_mono le_top le_rfl).trans (B.quotient_bound ha hl hη hz _ hp hc)

end Duet

/-! ## Ribbon matching -/

attribute [local instance 2000] Preorder.smallCategory

namespace Desk

variable [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]
variable {ι : Type} [Fintype ι]
  {P : ι → Pencil} {T : Panel P C} {m : Pole} {a : ℚ}


variable (D : Desk T m a) {X Y Z : Rectangle ι}
variable {i : ι}

abbrev whole (x : X ≤ rect m a) : Subobject D.V := T.W.cut x

abbrev level (x : X ≤ rect m a) (p : (P i).Point) (t : ℝ) : Subobject D.V :=
  ((T.jet X i p).level t).push (T.W.incl x)

omit [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C] in
section

lemma size_whole (x : X ≤ rect m a) : size (D.whole x) = X.vol :=
  (T.W.size_cut x).trans (D.laws.len _)

lemma level_zero (x : X ≤ rect m a) (p : (P i).Point) :
    D.level x p 0 = D.whole x := by
  rw [level, D.laws.jet_zero, Subobject.push_top]
  rfl

private lemma level_eq (x : X ≤ rect m a) (p : (P i).Point) (t) :
    D.level x p t = D.whole x ⊓
      ((D.X i).jet m p).level (t + (P i).baseline (a-X.2 i) p) := by
  rw [D.jet]
  exact D.laws.push_jet ..

lemma level_le (x : X ≤ rect m a) (p : (P i).Point) (t) :
    D.level x p t ≤ D.whole x := by rw [level_eq]; exact inf_le_left

private lemma pole (x : X ≤ rect m a) :
    D.whole x ≤ D.wire.cut x.1 := by
  rw [whole,D.laws.cut]
  exact inf_le_left

private lemma baseline (x : X ≤ rect m a) (p : (P i).Point) :
    D.whole x ≤ ((D.X i).jet m p).level (infy (P i) (a-X.2 i) p) := by
  rw [infy_real,← D.level_zero x p,D.level_eq,zero_add]
  exact inf_le_right

end

namespace Run
variable {D} {η : ℝ} (r : D.Run η)

lemma small_cut_le (n : ℕ) :
    r.smallCut n ≤ D.wire.cut (r.z_le n) :=
  T.W.cut_mono (show r.smallPole n ≤ rect (r.J.zH n) a from ⟨r.qx_le n,r.X.le⟩)
    (show rect (r.J.zH n) a ≤ rect m a from ⟨r.z_le n,le_rfl⟩)

abbrev center := r.J.center m
abbrev restrict := r.J.restrict (r.J.spot m m)

abbrev duet := r.J.duet D.X

/-- Input and output ribbons. -/
abbrev inp (X Y : Subobject D.V) : Subobject r.center :=
  r.J.ribbon (fun _ => X) (fun _ => Y)

abbrev out (Z : Subobject D.V) : Subobject r.center :=
  r.J.ribbon r.smallCut (fun _ => Z)

private lemma inp_span (x : X ≤ rect m a) (y : Y ≤ rect m a)
    (hx : X.Positive) (hy : Y.Positive)
    (w) (hw : w ∈ r.inp (D.whole x) (D.whole y)) :
    r.restrict w ∈ r.J.wire.span (X+Y).1 :=
  r.J.ribbon_span hw hx.1.le hy.1.le (fun _ => x.1) (fun _ => y.1)
    (fun n => le_add_of_nonneg_right (r.J.zH_nonneg n))
    (fun n => le_add_of_nonneg_right (r.J.zH_nonneg n))
    (fun _ => D.pole x) (fun _ => D.pole y)

private lemma out_span (z : Z ≤ rect m a) (hz : Z.Positive)
    (w) (hw : w ∈ r.out (D.whole z)) :
    r.restrict w ∈ r.J.wire.span Z.1 := by
  rw [← zero_add Z.1]
  exact r.J.ribbon_span hw (by simp) hz.1.le r.z_le (fun _ => z.1)
    (fun _ => (zero_add _).ge) (fun n => le_add_of_nonneg_right (r.J.zH_nonneg n))
    r.small_cut_le (fun _ => D.pole z)

private lemma out_deeper (z : Z ≤ rect m a) (w) (hw : w ∈ r.out (D.whole z))
    (p : (P i).Point) (t : ℚ)
    (hv : r.restrict w ∈ (r.duet.y i).deep p (t + (P i).baseline (a-Z.2 i) p)) :
    w ∈ r.out (D.level z p t) := by
  rw [← infy_real, ← Rat.cast_add] at hv
  rw [D.level_eq, ← infy_real, ← Rat.cast_add]
  exact r.J.ribbon_y_pull (D.X i) hw r.z_le r.small_cut_le hv

private def place : r.center ⟶ r.J.wire.obj (m+m) :=
  r.J.wire.toSpan r.restrict (r.J.restrict_mem D.wide.le D.wide.le (by
    intro n
    exact ⟨le_add_of_nonneg_right (r.J.zH_nonneg n), le_add_of_nonneg_right (r.J.zH_nonneg n)⟩))

private lemma emb_place (w) :
    r.J.wire.emb _ (ap r.place w) = r.restrict w :=
  r.J.wire.emb_ap_toSpan ..

/-- Diagonal kernel pulled back to the center. -/
def dark : Subobject r.center :=
  (r.duet.shade r.s.δ (m+m)).pull r.place

lemma killed {w} (hw : w ∈ r.dark) :
    cross.Killed (r.duet.light r.s.δ) Finset.univ (r.restrict w) := by
  rw [← emb_place]
  exact (r.duet.le_shade.mp le_rfl) _ ((mem_pull ..).mp hw)

private lemma thin {w Z} (hw : w ∈ r.out Z) (j) :
    r.restrict w ∈ (r.duet.x j).thin r.s.a := by
  rw [Ruler.thin, Ruler.mem_van]
  intro q
  exact r.J.ribbon_x (D.X j) hw (fun n => D.baseline (r.small_le n) q)

/-- Injectivity of curve restriction here. -/
lemma disjoint (Z) : r.out Z ⊓ r.dark = ⊥ := by
  rw [← le_bot_iff, FM.le_iff]
  intro w hw
  obtain ⟨hw,hk⟩ := (FM.mem_inf ..).mp hw
  rw [FM.mem_bot]
  apply r.J.restrict_injective (r.J.spot m m)
  rw [map_zero]
  exact Duet.inject (fun i _ => r.thin hw i) (r.killed hk)

open Duo

variable (x : X ≤ rect m a) (y : Y ≤ rect m a) (z : X+Y ≤ rect m a)
  (p : (P i).Point) (h k : ℚ)

/-- On matching pairs depth carries over (with slack). -/
lemma depth {u : ℚ} (hu : (u:ℝ) < h + k - η) :
    r.out (D.whole z) ⊓ (r.inp (D.level x p h) (D.level y p k) ⊔ r.dark) ≤
      r.out (D.level z p u) := by
  rw [FM.le_iff]
  intro w hw
  obtain ⟨ho,hi⟩ := (FM.mem_inf ..).mp hw
  obtain ⟨v,hv,t,ht,e⟩ := (FM.mem_sup ..).mp hi
  have hz := r.killed (show w-v ∈ r.dark from by simpa [← e])
  rw [map_sub] at hz
  have vx : r.restrict v ∈ (r.duet.x i).deep p (h + (P i).baseline (a-X.2 i) p) := by
    rw [← infy_real, ← Rat.cast_add]
    apply r.J.ribbon_x (D.X i) hv
    intro _
    rw [D.level_eq, Rat.cast_add, infy_real]
    exact inf_le_right
  have vy : r.restrict v ∈ (r.duet.y i).deep p (k + (P i).baseline (a-Y.2 i) p) := by
    rw [← infy_real, ← Rat.cast_add]
    apply r.J.ribbon_y (D.X i) hv
    intro _
    rw [D.level_eq, Rat.cast_add, infy_real]
    exact inf_le_right
  apply r.out_deeper z w ho
  rw [← infy_real, ← Rat.cast_add]
  apply Duet.compare (r.thin ho) hz (van_deep vx vy)
  rw [Rat.cast_add, infy_real]
  have ha : 0 ≤ r.s.a := Rat.cast_nonneg.mp r.s.a_pos.le
  have le : (P i).baseline (a-r.s.a) p + (P i).baseline (a-(X+Y).2 i) p ≤
      (P i).baseline (a-X.2 i) p + (P i).baseline (a-Y.2 i) p := by
    rw [← Pencil.baseline_add, ← Pencil.baseline_add]
    exact Pencil.baseline_mono _ _ (by change _ + (_ - (X.2 i + Y.2 i)) ≤ _; linarith)
  linarith [r.s.a_lt,r.s.lt_α,r.s.small]

private lemma background
    {w} (hw : w ∈ r.inp (D.whole x) (D.whole y) ⊔ r.out (D.whole z)) (j) :
    (r.duet.duo j).Past ((X+Y).2 j+r.s.a) (r.restrict w) := by
  obtain ⟨v,hv,t,ht,rfl⟩ := (FM.mem_sup ..).mp hw
  rw [← sub_neg_eq_add v, map_sub]
  refine Past.sub (past_thin (u:=X.2 j) (v:=Y.2 j) ?_ ?_ ?_)
    (past_thin (r.thin (Subobject.neg_mem _ ht) j) ?_ (add_comm ..).le)
  · rw [Ruler.thin, Ruler.mem_van]
    exact fun q => r.J.ribbon_x (D.X j) hv (fun _ => D.baseline x q)
  · rw [Ruler.thin, Ruler.mem_van]
    exact fun q => r.J.ribbon_y (D.X j) hv (fun _ => D.baseline y q)
  · exact le_add_of_nonneg_right (Rat.cast_nonneg.mp r.s.a_pos.le)
  · rw [Ruler.thin, Ruler.mem_van]
    exact fun q => r.J.ribbon_y (D.X j) (Subobject.neg_mem _ ht) (fun _ => D.baseline z q)

/-- Rank bound on the sum, working at the pole of X+Y. -/
lemma joint_bound (hx : X.Positive) (hy : Y.Positive)
    {c : ℝ} (hc : (1-η)*(r.s.a:ℝ)^Fintype.card ι ≤ c) :
    dirDist (r.inp (D.whole x) (D.whole y) ⊔ r.out (D.whole z)) r.dark ≤
      c * rankBound (fun j => (X+Y).2 j) (X+Y).1.width η := by
  have hz := hx.add hy
  let S := r.inp (D.whole x) (D.whole y) ⊔ r.out (D.whole z)
  let f : (S : r.J.U.UL) ⟶ r.J.wire.obj (X+Y).1 :=
    r.J.wire.toSpan (r.restrict ∘ₗ ap S.arrow) (fun t => by
      obtain ⟨v,hv,w,hw,e⟩ := (FM.mem_sup ..).mp (arrow_mem S t)
      rw [LinearMap.comp_apply, ← e, map_add]
      exact add_mem (r.inp_span x y hx hy _ hv) (r.out_span z hz _ hw))
  have e (t) : r.J.wire.emb _ (ap f t) = r.restrict (ap S.arrow t) :=
    r.J.wire.emb_ap_toSpan ..
  have le : (X+Y).1 ≤ m+m := add_le_add x.1 y.1
  have h : S.arrow ≫ r.place = f ≫ r.J.wire.incl le := by
    apply ap_ext
    intro t
    rw [ap_comp, ap_comp, ← r.J.wire.emb_inj, emb_place, r.J.wire.emb_incl, e]
  change dirDist S r.dark ≤ _
  rw [← Subobject.push_arrow_top S, dark, dirDist_push, ← Subobject.pull_comp, h,
    Subobject.pull_comp, r.duet.shade_pull, ← dirDist_push]
  refine r.duet.shade_bound r.ready D.tall r.J.lengths_wire r.small
    (fun j => (hz.2 j).le) hz.1.le hc _ ?_
  intro w hw
  obtain ⟨t,_,rfl⟩ := (mem_push ..).mp hw
  rw [e]
  exact r.background x y z (arrow_mem ..)

end Run
end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
