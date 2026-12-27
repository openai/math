module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Pinch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Ultra
import Mathlib.Algebra.Group.Pi.Units

/-!
# Cell ultraproduct interface
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Filter Topology
open scoped Classical

universe u v w t

-- separate universes for fields
/-- An available category and cell. -/
structure World where
  C : Type u
  [cat : Category.{v} C]
  [ab : Abelian C]
  [lt : Length C]
  X : C

attribute [instance] World.cat World.ab World.lt

variable {I : Type t}

/-- Convergence of cell endomorphisms with scale factors. -/
structure Gather (P : I → World) (Q : World) (l : Ultrafilter I) (w : I → ℝ) where
  lim : (∀ i, End (P i).X) →+* End Q.X
  congr {x y} : (∀ᶠ i in l, x i = y i) → lim x = lim y
  rank (x) : Tendsto (fun i => w i * rk (x i).asHom) l (𝓝 (rk (lim x).asHom))
  matrix {J K : Type} [Finite J] [Finite K]
      (x : ∀ i, Matrix J K (End (P i).X)) (y : Matrix J K (End Q.X)) :
    (∀ j k, y j k = lim (fun i => x i j k)) →
    Tendsto (fun i => w i * matrixRank len (x i)) l (𝓝 (matrixRank len y))

theorem gather (P : I → World.{u,v}) (l : Ultrafilter I) [CountablyIncomplete l]
    (w : I → ℝ) (nw : ∀ i, 0 ≤ w i) (a : ℝ) (len_eq : ∀ i, w i * len (P i).X = a) :
    ∃ Q : World.{max u t, max u v t},
    Length.Complete Q.C ∧ len Q.X = a ∧ Nonempty (Gather P Q l w) := by
  let U := Ultra.scaled (fun i => (P i).C) l w
  have wpos := Eventually.of_forall (f := (l : Filter I)) nw
  let X : U.UL := ⟨fun i => (P i).X, Ultra.scaled_bounded (a := a)
    (.of_forall fun i => (len_eq i).le)⟩
  refine ⟨{ C := U.UL, X := X }, inferInstance, ?_, ⟨{
    lim := endArrow X
    congr := fun h => endArrow_congr X h
    rank := fun x => Ultra.scaled_tendsto_rk wpos X X _
    matrix := ?_
  }⟩⟩
  · refine tendsto_nhds_unique (Ultra.scaled_tendsto_len wpos X) ?_
    exact tendsto_const_nhds.congr (fun i => (len_eq i).symm)
  · intro _ _ _ _
    exact scaled_tendsto_matrixRank wpos X

open Keys

private lemma mesh_filter : ∃ u : Ultrafilter Level, CountablyIncomplete u ∧
    ∀ k : Key, ∀ᶠ l : Level in u, k ∈ l := by
  let u := Ultrafilter.of (atTop : Filter (Finset Key))
  let v := u.map Finset.toList
  have h (k : Key) : ∀ᶠ l : Level in v, k ∈ l := by
    change ∀ᶠ s : Finset Key in u, k ∈ s.toList
    refine Ultrafilter.of_le _ (eventually_atTop.mpr ?_)
    exact ⟨{k}, fun t ht => Finset.mem_toList.mpr (ht (by simp))⟩
  let ks : ℕ ↪ Key := Infinite.natEmbedding Key
  refine ⟨v, CountablyIncomplete.of_sets (fun i => {l | ks i ∈ l}) (fun i => h _) ?_, h⟩
  ext l
  refine iff_of_false (fun all => ?_) id
  exact (Set.infinite_range_of_injective ks.injective)
    (l.toFinset.finite_toSet.subset (by
      rintro a ⟨i,rfl⟩
      exact List.mem_toFinset.mpr (Set.mem_iInter.mp all i)))

lemma loupe (P : World.{u,u}) :
    ∃ Q : World.{u,u}, Length.Complete Q.C ∧ Nonempty (Loupe P.X Q.X) := by
  obtain ⟨l, inst, full⟩ := mesh_filter
  obtain ⟨Q, c, h, ⟨g⟩⟩ := gather (fun _ => P) l (fun _ => 1) (fun _ => zero_le_one)
    (len P.X) (fun _ => one_mul _)
  refine ⟨Q, c, ⟨{
    u := l
    lim := g.lim
    len_eq := h
    sat := fun k _ _ h => g.congr ((full k).mono h)
    rank := ?_
    matrix := ?_
  }⟩⟩
  · intro x
    simpa only [one_mul] using g.rank x
  · intro _ _ _ _ x y e
    simpa only [one_mul] using g.matrix x y e

end BSDSpec.Timepiece.Comb.Mesh

end

/-!
# Selecting an extreme optimum

Compactness from an ultraproduct hypothesis, including for criteria
merely upper semicontinuous.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSDSpec.Timepiece.Comb.Mesh

open Filter Set Topology

universe u v
variable {P : Type u} {T : Type v}

/-- Ultralimit compactness in superlevel-set form. -/
def CompactUp (s : P → T → ℝ) : Prop :=
  ∀ {I : Type v} (w : Ultrafilter I) [BSD.SharedCat.CountablyIncomplete w]
    (p : I → P), ∃ q : P, ∀ t r, (∀ᶠ i in w, r ≤ s (p i) t) → r ≤ s q t

section
variable [LinearOrder T] {s : P → T → ℝ}

def Approx (s : P → T → ℝ) (v : T → ℝ) (i : T) : Prop :=
  ∀ n : ℕ, ∃ p, ∀ j ≤ i, v j - 1/(n+1 : ℝ) ≤ s p j

lemma achieve [Nonempty P] (h : CompactUp s) (v : T → ℝ) (S : Set T)
    (ha : ∀ i ∈ S, Approx s v i) : ∃ p, ∀ i ∈ S, v i ≤ s p i := by
  obtain hemp | hs := S.eq_empty_or_nonempty
  · simp [hemp]
  have : Nonempty S := hs.coe_sort
  let w : Ultrafilter (S × ℕ) := Ultrafilter.of (atTop ×ˢ atTop)
  have fst : Tendsto Prod.fst (w : Filter (S × ℕ)) atTop :=
    tendsto_fst.mono_left (Ultrafilter.of_le _)
  have snd : Tendsto Prod.snd (w : Filter (S × ℕ)) atTop :=
    tendsto_snd.mono_left (Ultrafilter.of_le _)
  have : BSD.SharedCat.CountablyIncomplete w := ⟨Prod.snd, snd⟩
  choose p hp using fun i : S × ℕ => ha i.1 i.1.property i.2
  obtain ⟨q, hq⟩ := h w p
  refine ⟨q, fun i hi => ?_⟩
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
  apply (lt_sub_comm.mp hn).not_ge
  apply hq i
  refine ((fst.eventually (eventually_ge_atTop ⟨i,hi⟩)).and
    (snd.eventually (eventually_ge_atTop n))).mono fun j hj => ?_
  exact le_trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hj.2)) _) (hp j i hj.1)

/-- Lexicographic optimization. -/
lemma lex [Nonempty P] [WellFoundedLT T] (h : CompactUp s) (bd : ∀ p i, s p i ≤ 1) :
    ∃ x, ∀ i p, (∀ j < i, s p j = s x j) → s p i ≤ s x i := by
  let v : T → ℝ := wellFounded_lt.fix fun i r =>
    sSup {z | ∃ p, (∀ j hj, r j hj ≤ s p j) ∧ z = s p i}
  let values (i : T) := {z | ∃ p, (∀ j < i, v j ≤ s p j) ∧ z = s p i}
  have rec_eq (i) : v i = sSup (values i) := WellFounded.fix_eq _ _ _
  have approx (i) : Approx s v i := by
    induction i using WellFoundedLT.induction
    rename_i i ih
    obtain ⟨p,hp⟩ := achieve h v (Iio i) ih
    have ne : (values i).Nonempty := ⟨_,p,hp,rfl⟩
    intro n
    have lt : v i - 1/(n+1 : ℝ) < sSup (values i) := by
      rw [← rec_eq]; exact sub_lt_self _ (by positivity)
    obtain ⟨_, ⟨q,hq,rfl⟩,better⟩ := exists_lt_of_lt_csSup ne lt
    refine ⟨q, fun j hj => ?_⟩
    obtain rfl | hji := eq_or_lt_of_le hj
    · exact better.le
    · exact (sub_le_self _ (by positivity)).trans (hq _ hji)
  obtain ⟨x,hx⟩ := achieve h v univ (fun i _ => approx i)
  refine ⟨x, fun i p e => le_trans ?_ (hx i trivial)⟩
  rw [rec_eq]
  refine le_csSup ⟨1, ?_⟩ ⟨p, fun j hj => (hx j trivial).trans (e j hj).ge, rfl⟩
  rintro _ ⟨q,_,rfl⟩; exact bd q i

end

/-- Splitting inequality. Handles empty pieces. -/
def Extreme (s : P → T → ℝ) (x : P) : Prop :=
  ∀ (y z : P) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    (∀ i, (a+b) * s x i ≤ a * s y i + b * s z i) →
    ∀ i, a * s y i = a * s x i

theorem select [Nonempty P] (s : P → T → ℝ) (bd : ∀ p i, s p i ≤ 1)
    (h : CompactUp s) (t : T) :
    ∃ x, (∀ y, s y t ≤ s x t) ∧ Extreme s x := by
  let : LinearOrder T := IsWellOrder.linearOrder WellOrderingRel
  have : WellFoundedLT T := WellOrderingRel.isWellOrder.wf
  let e : WithBot T → T := WithBot.recBotCoe t id
  let f p i := s p (e i)
  have hf : CompactUp f := by
    intro I w c p
    obtain ⟨q,hq⟩ := h w p
    exact ⟨q, fun i => hq (e i)⟩
  obtain ⟨x,m⟩ := lex hf (fun _ _ => bd _ _)
  refine ⟨x, fun p => m ⊥ p (by simp), ?_⟩
  intro y z a b ha hb avg
  have both (i) : a * f y i = a * f x i ∧ b * f z i = b * f x i := by
    induction i using WellFoundedLT.induction
    rename_i i ih
    have step (p : P) (r : ℝ) (hr : 0 ≤ r)
        (h : ∀ j < i, r * f p j = r * f x j) :
        r * f p i ≤ r * f x i := by
      obtain rfl | pos := eq_or_lt_of_le hr
      · simp
      · exact mul_le_mul_of_nonneg_left (m i p (fun j hj => mul_left_cancel₀ pos.ne' (h j hj))) hr
    have l := step y a ha (fun j hj => (ih j hj).1)
    have r := step z b hb (fun j hj => (ih j hj).2)
    have h : (a+b) * f x i ≤ a * f y i + b * f z i := avg _
    exact ⟨le_antisymm l (by linarith only [h,r]), le_antisymm r (by linarith only [h,l])⟩
  exact fun i => (both i).1

end BSDSpec.Timepiece.Comb.Mesh

namespace BSDSpec.Timepiece.Comb.Mesh

/-! ## Optimizing -/

open Filter Topology

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical

universe u v w t d
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
  {R : Type w} [Ring R]

-- worlds allow separate universes
/-- Trial satisfying the unit constraints S. -/
structure Trial (S : Set R) where
  p : World.{u,v}
  pos : 0 < len p.X
  act : R →+* End p.X
  units : ∀ x ∈ S, IsUnit (act x)

abbrev TypesInUniverseOf (_ : Type u) := Type u

abbrev Model (S : Set R) : TypesInUniverseOf (Trial.{u,v,w} S) :=
  {m : Trial.{u,v,w} S // Length.Complete m.p.C}

def mark (S : Set R) (A : Subring R) (m : Model S)
    (q : {q : Challenge R // q.In A}) : ℝ :=
  score q.val m.val.act

/-! ## Bounds -/

def lower : Challenge R → ℝ
  | @Challenge.low _ I _ _ _ _ => -Nat.card I
  | .high _ => 0

lemma raw_bounds (q : Challenge R) (ρ : R →+* End X) :
    lower q * len X ≤ raw q ρ ∧ raw q ρ ≤ len X := by
  cases q with
  | low m =>
    rw [lower, raw, neg_mul, ← block_rank, ← rows_len]
    exact ⟨neg_le_neg (rk_le_len_source _),
      (neg_nonpos.mpr (rk_nonneg _)).trans (len_nonneg _)⟩
  | high x =>
    rw [raw, lower, zero_mul]
    exact ⟨stableRank_nonneg _, stableRank_le_len _⟩

section
variable {S : Set R}

lemma model_limit {I : Type t} (l : Ultrafilter I) [CountablyIncomplete l]
    (m : I → Trial.{u,v,w} S) :
    ∃ n : Model.{max u t, max u v t,w} S, ∀ q a,
    (∀ᶠ i in l, a ≤ score q (m i).act) → a ≤ score q n.val.act := by
  let w i := (len (m i).p.X)⁻¹
  have nw (i) : 0 ≤ w i := inv_nonneg.mpr (m i).pos.le
  obtain ⟨Q, c, h, ⟨g⟩⟩ := gather (fun i => (m i).p) l w nw 1
    (fun i => inv_mul_cancel₀ (m i).pos.ne')
  let ρ := g.lim.comp (RingHom.pi fun i => (m i).act)
  have ha (x) (hx : x ∈ S) : IsUnit (ρ x) :=
    (Pi.isUnit_iff.mpr (fun i => (m i).units x hx)).map g.lim
  refine ⟨⟨⟨Q, by rw [h]; exact one_pos, ρ, ha⟩, c⟩, ?_⟩
  intro q a ev
  change a ≤ score q ρ
  rw [score, h, div_one]
  cases q with
  | low x =>
    refine ge_of_tendsto (g.matrix (fun i => x.map (m i).act) (x.map ρ)
      (fun _ _ => rfl)).neg ?_
    refine ev.mono fun i he => ?_
    rwa [score, raw, neg_div, div_eq_inv_mul] at he
  | high x =>
    apply le_stableRank
    intro k
    rw [← map_pow]
    refine ge_of_tendsto (g.rank (fun i => (m i).act (x^k))) ?_
    refine ev.mono fun i he => ?_
    rw [map_pow]
    rw [score, raw, div_eq_inv_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left (stableRank_le_rk_pow _ k) (nw i))

lemma best (m : Trial.{u,v,w} S) (A : Subring R)
    (q : {q : Challenge R // q.In A}) :
    ∃ n : Model.{max u v w 1,max u v w 1,w} S,
      score q.val m.act ≤ mark S A n q ∧ Extreme (mark S A) n := by
  let l := hyperfilter (ULift.{max u v w 1} ℕ)
  obtain ⟨p, hp⟩ := model_limit l (fun _ => m)
  have : Nonempty (Model.{max u v w 1,max u v w 1,w} S) := ⟨p⟩
  have bd (n : Model.{max u v w 1,max u v w 1,w} S) (x) : mark S A n x ≤ 1 :=
    (div_le_one n.val.pos).mpr (raw_bounds _ _).2
  obtain ⟨n, max, e⟩ := select (mark S A) bd (by
    intro I l ci fam
    obtain ⟨n, hn⟩ := model_limit l (fun i => (fam i).val)
    exact ⟨n, fun x => hn x.val⟩) q
  exact ⟨n, (hp q.val _ (.of_forall fun _ => le_rfl)).trans (max p), e⟩

variable {A B : Subring R}

private lemma child [Length.Complete C] (m : Model.{u,v,w} S) (ρ : R →+* End X)
    (units : ∀ x ∈ S, IsUnit (ρ x)) :
    ∃ n : Model.{u,v,w} S,
      ∀ q, raw q.val ρ = len X * mark S A n q := by
  obtain zero | pos := eq_or_lt_of_le (len_nonneg X)
  · refine ⟨m, fun q => ?_⟩
    have ⟨l,h⟩ := raw_bounds q.val ρ
    rw [← zero, mul_zero] at l
    rw [← zero] at h
    rw [← zero, zero_mul]
    exact le_antisymm h l
  · refine ⟨⟨⟨{ C, X }, pos, ρ, units⟩, inferInstance⟩, fun q => ?_⟩
    change _ = len X * score q.val ρ
    rw [score, mul_div_cancel₀ _ pos.ne']

private lemma high_unit (ρ : R →+* End X) (x : R) :
    raw (.high x) ρ = len X ↔ IsUnit (ρ x) := stableRank_eq_len_iff _

private lemma split [Length.Complete C] {Y : C}
    (sub : S ⊆ A) (m : Model.{u,v,w} S) (e : Extreme (mark S A) m)
    (ρ : R →+* End X) (τ : R →+* End Y)
    (avg : ∀ q, (len X + len Y) * mark S A m q ≤ raw q.val ρ + raw q.val τ) :
    ∀ q, raw q.val ρ = len X * mark S A m q := by
  have unit (x) (hx : x ∈ S) : IsUnit (ρ x) ∧ IsUnit (τ x) := by
    let q : {q : Challenge R // q.In A} := ⟨.high x, sub hx⟩
    have one : mark S A m q = 1 := by
      rw [mark, score, (high_unit m.val.act x).mpr (m.val.units x hx), div_self m.val.pos.ne']
    have h := avg q
    rw [one, mul_one] at h
    have l := (raw_bounds q.val ρ).2
    have r := (raw_bounds q.val τ).2
    have hx : raw q.val ρ = len X := le_antisymm l (by linarith only [h,r])
    have hy : raw q.val τ = len Y := le_antisymm r (by linarith only [h,l])
    exact ⟨(high_unit _ _).mp hx, (high_unit _ _).mp hy⟩
  obtain ⟨n, hn⟩ := child (A := A) m ρ (fun x h => (unit x h).1)
  obtain ⟨p, hp⟩ := child (A := A) m τ (fun x h => (unit x h).2)
  intro q
  refine (hn q).trans (e n p (len_nonneg X) (len_nonneg Y) ?_ q)
  intro i; rw [← hn, ← hp]; exact avg i

attribute [local instance] Abelian.hasFiniteBiproducts

private def move (σ : R →+* R) (ρ : R →+* End X) (K : Type) [Finite K] :=
  (echo K).comp (ρ.comp σ)

omit [Length C] in
private lemma move_eq {σ : R →+* R} (fixes : ∀ x ∈ A, σ x = x)
    (ρ : R →+* End X) (K : Type) [Finite K] (x) (hx : x ∈ A) :
    move σ ρ K x = echo K (ρ x) := by
  change echo K (ρ (σ x)) = _
  rw [fixes _ hx]

private lemma raw_move {σ : R →+* R} (fixes : ∀ x ∈ A, σ x = x)
    (ρ : R →+* End X) (K : Type) [Finite K]
    (q : Challenge R) (hq : q.In A) :
    Nat.card K * raw q ρ ≤ raw q (move σ ρ K) := by
  cases q with
  | low x =>
    have e : x.map (move σ ρ K) = (x.map ρ).map (echo K) :=
      Matrix.ext fun _ _ => move_eq fixes ρ K _ (hq ..)
    rw [raw, raw, e, echo_matrixRank, mul_neg]
  | high x =>
    rw [raw, raw, move_eq fixes ρ K x hq]
    apply le_stableRank
    intro n
    rw [← map_pow]
    change _ ≤ rk ((echo K) _).asHom
    rw [echo_rank]
    exact mul_le_mul_of_nonneg_left (stableRank_le_rk_pow _ _) (Nat.cast_nonneg _)

private lemma raw_chop {Y : C} (f : X ⟶ Y) [Mono f]
    (α : R →+* End X) (ρ : R →+* End Y) (β : R →+* End (cokernel f))
    (h : ∀ r, f ≫ (ρ r).asHom = (α r).asHom ≫ f)
    (g : ∀ r, cokernel.π f ≫ (β r).asHom = (ρ r).asHom ≫ cokernel.π f)
    (q : Challenge R) :
    raw q ρ ≤ raw q α + raw q β := by
  cases q with
  | low x =>
    rw [raw, raw, raw, ← neg_add, neg_le_neg_iff]
    exact triangle_block _ _ _ f (cokernel.π f) (cokernel.condition f)
      (fun _ _ => h _) (fun _ _ => g _)
  | high x =>
    exact (stableRank_shortExact (.mk (ShortComplex.exact_cokernel f))
      (x := α x) (y := ρ x) (z := β x) (h x).symm (g x).symm).le

omit [Length C] in
private lemma move_intertwine (σ : R →+* R) (ρ : R →+* End X)
    (comm : ∀ r, ∀ x ∈ B, Commute (σ r) x)
    {K L : Type} [Finite K] [Finite L]
    (y : Matrix L K (End X)) (hy : ∀ l k, y l k ∈ B.map ρ) (r : R) :
    block y ≫ (move σ ρ L r).asHom = (move σ ρ K r).asHom ≫ block y := by
  ext
  simp [move, echo_apply]
  rename_i l k
  obtain ⟨x,hx,e⟩ := hy l k
  rw [← e]
  exact (comm r x hx).map ρ

variable (m : Model.{u,v,w} S)

private lemma restrict {σ : R →+* R} (fixes : ∀ x ∈ A, σ x = x)
    (sub : S ⊆ A) (e : Extreme (mark S A) m)
    {K : Type} [Finite K] {Y : m.val.p.C}
    (f : Y ⟶ Rows K m.val.p.X) [Mono f]
    (α : R →+* End Y) (β : R →+* End (cokernel f))
    (u : ∀ r, f ≫ (move σ m.val.act K r).asHom = (α r).asHom ≫ f)
    (h : ∀ r, cokernel.π f ≫ (β r).asHom =
      (move σ m.val.act K r).asHom ≫ cokernel.π f) :
    (∀ q, raw q.val α = len Y * mark S A m q) ∧
    (∀ q, raw q.val β = len (cokernel f) * mark S A m q) := by
  have := m.property
  suffices ∀ q, (len Y + len (cokernel f)) * mark S A m q ≤ raw q.val α + raw q.val β by
    refine ⟨split sub m e α β this, split sub m e β α (fun q => ?_)⟩
    rw [add_comm, add_comm (raw _ _)]
    apply this
  intro q
  apply le_trans _ (raw_chop f _ _ _ u h _)
  apply le_trans _ (raw_move fixes m.val.act K q.val q.property)
  rw [len_add_len_cokernel, rows_len, mul_assoc, mark, score, mul_div_cancel₀ _ m.val.pos.ne']

private lemma null_transfer {Y : m.val.p.C} (α : R →+* End Y)
    (h : ∀ q, raw q.val α = len Y * mark S A m q)
    {I J : Type} [Finite I] [Finite J] (x : Matrix J I R)
    (hx : ∀ j i, x j i ∈ A) :
    nullity (x.map α) * len m.val.p.X = nullity (x.map m.val.act) * len Y := by
  have e := h ⟨.low x, hx⟩
  rw [mark, score, ← mul_div_assoc, eq_div_iff m.val.pos.ne'] at e
  change (-matrixRank len _)*_ = _*(-matrixRank len _) at e
  unfold nullity
  rw [neg_mul, mul_neg, neg_inj] at e
  rw [sub_mul, sub_mul, e]
  ring

private lemma visible_transfer {Y : m.val.p.C} (α : R →+* End Y)
    (h : ∀ q, raw q.val α = len Y * mark S A m q)
    {I J T : Type} [Finite I] [Finite J] [Finite T] (p : T → I) (x : Matrix J I R)
    (hx : ∀ j i, x j i ∈ A) :
    visible p (x.map α) * len m.val.p.X = visible p (x.map m.val.act) * len Y := by
  have map {W : m.val.p.C} (γ : R →+* End W) :
      clamp p (x.map γ) = (clamp p x).map γ := by
    ext j i
    cases j
    · rfl
    · simp [clamp]
  rw [visible, visible, map, map, sub_mul, sub_mul,
    null_transfer m α h x hx, null_transfer m α h (clamp p x)]
  rintro (j|t) i
  · exact hx j i
  · simp [clamp]
    split <;> simp

private lemma independent {σ : R →+* R} (fixes : ∀ x ∈ A, σ x = x)
    (comm : ∀ r, ∀ x ∈ B, Commute (σ r) x)
    (sub : S ⊆ A) (e : Extreme (mark S A) m) :
    Independent (A.map m.val.act) (B.map m.val.act) := by
  intro I J K L T _ _ _ _ _ p x y hx hy
  choose a ha he using hx
  let z := Matrix.of a
  have ex : x = z.map m.val.act := Matrix.ext fun _ _ => (he ..).symm
  obtain ⟨α, u⟩ := act_kernel (block y) _ _ (move_intertwine σ m.val.act comm y hy)
  obtain ⟨β, h⟩ := act_cokernel _ _ _ u
  obtain ⟨r,s⟩ := restrict m fixes sub e _ α β u h
  rw [ex, nullity_joint p _ y (z.map α) (z.map β)]
  · rw [visible_transfer m β s _ z ha, len_cokernel,
      (rk_eq_len_source_iff _).mpr inferInstance, len_kernel, sub_sub_cancel, block_rank]
  · intro j i
    have v := u (a j i)
    rw [move_eq fixes _ _ _ (ha j i)] at v
    exact v
  · intro j i
    have v := h (a j i)
    rw [move_eq fixes _ _ _ (ha j i)] at v
    exact v
  · apply mul_right_cancel₀ m.val.pos.ne'
    rw [add_mul, null_transfer m α r z ha, null_transfer m β s z ha, ← mul_add,
      len_add_len_cokernel, rows_len]
    ring

end

public theorem improve (ρ : R →+* End X) (ne : 0 < len X) (A B : Subring R) (σ : R →+* R)
    (fixes : ∀ x ∈ A, σ x = x)
    (comm : ∀ r, ∀ x ∈ B, Commute (σ r) x)
    (q : Challenge R) (hq : q.In A) :
    Optimized ρ A B q := by
  let S : Set R := {x | x ∈ A ∧ IsUnit (ρ x)}
  let m : Trial.{u,v,w} S := ⟨{ C, X }, ne, ρ, fun _ h => h.2⟩
  obtain ⟨n, h, e⟩ := best m A ⟨q,hq⟩
  exact ⟨n.val.p.C, _, _, _, n.property, n.val.p.X, n.val.act, n.val.pos, h,
    fun _ hx un => n.val.units _ ⟨hx,un⟩, independent n fixes comm (fun _ h => h.1) e⟩

end BSDSpec.Timepiece.Comb.Mesh

end
end OAI.NumberTheory.BirchSwinnertonDyer
