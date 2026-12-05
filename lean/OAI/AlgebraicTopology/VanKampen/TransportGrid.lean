module

public import OAI.AlgebraicTopology.VanKampen.Subdivision

namespace OAI

@[expose] public section

/-!
# Parallel transport through the cover
-/
namespace AlgebraicTopology.VanKampen
noncomputable section
open Set
open scoped unitInterval
variable {X G ι : Type*} [TopologicalSpace X] [Group G] {x y z : X}
variable {a b c d : I}

/-- Local transport setup. -/
structure TransportCover {U : ι → Set X} (T : ∀ i, Transport (U i) G) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  agrees : AgreesOnOverlaps T

namespace TransportCover
variable {U : ι → Set X} {T : ∀ i, Transport (U i) G} (w : TransportCover T)
include w

/-- The extension (unique with base value `1`). -/
def prefixVal (p : C(I, X)) : I → G := (Parallel.extend w.isOpen w.cover w.agrees p).choose

@[simp] lemma prefix_zero (p) : w.prefixVal p 0 = 1 :=
  (Parallel.extend w.isOpen w.cover w.agrees p).choose_spec.1

lemma parallel (p) : Parallel T p (w.prefixVal p) 1 :=
  (Parallel.extend w.isOpen w.cover w.agrees p).choose_spec.2

/-- Use relative values so we can compare/reparameterize pieces. -/
def increment (p : C(I, X)) (a b : I) := (w.prefixVal p a)⁻¹ * w.prefixVal p b

@[simp] lemma zero_increment (p) : w.increment p 0 a = w.prefixVal p a := by simp [increment]
@[simp] lemma self_increment (p) : w.increment p a a = 1 := by simp [increment]
lemma split_increment (p) (a b c : I) : w.increment p a b * w.increment p b c =
    w.increment p a c := by simp only [increment]; group

lemma increment_on_chart (p : C(I, X)) (h : a ≤ b) (i : ι) (u) : w.increment p a b =
    (T i).subpathValue p h u := by
  unfold increment
  rw [← w.parallel p i h le_top u]; group

lemma constant (x : X) : w.increment (ContinuousMap.const I x) a b = 1 := by
  have fi (c : I) : w.prefixVal (ContinuousMap.const I x) c = 1 := by
    obtain ⟨i, hx⟩ := w.cover x
    rw [← zero_increment,
      w.increment_on_chart (.const I x) (show (0 : I) ≤ c from bot_le) i (show MapsTo _ _ (U i) from fun _ _ => hx)]
    exact (T i).subpathValue_const _ _ _ x (fun _ _ => rfl)
  simp [increment, fi]

/-- Reparameterize along a (weakly) monotone map. -/
lemma reparam (p : C(I, X)) (f : C(I, I)) (h : Monotone f) :
    w.increment (p.comp f) a b = w.increment p (f a) (f b) := by
  have hh : Parallel T (p.comp f) (fun s => w.increment p (f 0) (f s)) 1 := by
    intro i r s hrs _ hm
    have hu : MapsTo p (Icc (f r) (f s)) (U i) := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hrs f.continuous.continuousOn ht
      exact hm hy
    let S := Transport.clipped p (h hrs) hu
    have hv : (T i).subpathValue (p.comp f) hrs hm = w.increment p (f r) (f s) := by
      rw [w.increment_on_chart p (h hrs) i hu,
        Transport.subpathValue_clipped (T i) p (h hrs) (h hrs) hu le_rfl le_rfl hu,
        Transport.subpathValue_via (T i) (p.comp f) hrs hm S ((segmentPath r s).map f.continuous) ?_]
      · apply Transport.path_homotopic
        apply SimplyConnectedSpace.paths_homotopic
      · intro t
        change p (f _) = p (clip _ _ (f (segmentPath r s t)))
        rw [clip_eq (show f (segmentPath r s t) ∈ Icc (f r) (f s) from
          ⟨h (segmentPath_within hrs t).1, h (segmentPath_within hrs t).2⟩)]
    rw [hv]; apply w.split_increment
  have e : w.prefixVal (p.comp f) = fun s => w.increment p (f 0) (f s) :=
    funext fun _ => Parallel.uniqueOn w.isOpen w.cover (w.parallel _) hh _ le_top (by simp)
  simp only [increment, e]; group

-- rectangular grid with square parameterized (time,space). Horizontal in space.
omit w in
def horizontal (F : C(I×I, X)) (a : I) : C(I, X) := ⟨fun t => F (a, t), by fun_prop⟩
omit w in
def vertical (F : C(I×I, X)) (b : I) : C(I, X) := ⟨fun t => F (t, b), by fun_prop⟩

lemma increment_square (F : C(I×I, X)) (h : a ≤ b) (k : c ≤ d) (i : ι)
    (m : MapsTo F (Icc a b ×ˢ Icc c d) (U i)) :
    w.increment (horizontal F a) c d * w.increment (vertical F d) a b =
    w.increment (vertical F c) a b * w.increment (horizontal F b) c d := by
  let R : C(I×I, U i) :=
    { toFun t := ⟨F (clip a b t.1, clip c d t.2), m ⟨clip_mem h _, clip_mem k _⟩⟩
      continuous_toFun := by fun_prop }
  have m₁ {u : I} (hu : u ∈ Icc a b) : MapsTo (horizontal F u) (Icc c d) (U i) :=
    fun t ht => m ⟨hu, ht⟩
  have m₂ {t : I} (ht : t ∈ Icc c d) : MapsTo (vertical F t) (Icc a b) (U i) :=
    fun u hu => m ⟨hu, ht⟩
  let xrun (u : I) := (Path.refl u).prod (segmentPath c d)
  let trun (t : I) := (segmentPath a b).prod (Path.refl t)
  have hx (u : I) (hu : u ∈ Icc a b) : w.increment (horizontal F u) c d =
      ((T i).pull R).path (xrun u) := by
    rw [w.increment_on_chart _ k i (m₁ hu)]
    apply (T i).subpathValue_via; intro t
    change F (u, _) = F (clip a b u, clip c d (segmentPath c d t))
    rw [clip_eq hu, clip_eq (segmentPath_within k t)]
  have ht (s : I) (hu : s ∈ Icc c d) : w.increment (vertical F s) a b =
      ((T i).pull R).path (trun s) := by
    rw [w.increment_on_chart _ h i (m₂ hu)]
    apply (T i).subpathValue_via; intro t
    change F (_, s) = F (clip a b (segmentPath a b t), clip c d s)
    rw [clip_eq hu, clip_eq (segmentPath_within h t)]
  rw [hx a ⟨le_rfl, h⟩, hx b ⟨h, le_rfl⟩, ht c ⟨le_rfl, k⟩, ht d ⟨k, le_rfl⟩,
    ← Transport.path_trans, ← Transport.path_trans]
  apply Transport.path_homotopic; apply SimplyConnectedSpace.paths_homotopic

lemma rectangle (F : C(I×I, X)) :
    w.increment (horizontal F 0) 0 1 * w.increment (vertical F 1) 0 1 =
    w.increment (vertical F 0) 0 1 * w.increment (horizontal F 1) 0 1 := by
  obtain ⟨t, e, p, ⟨n, hn⟩, q⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (fun i => (w.isOpen i).preimage F.continuous) (fun x _ => mem_iUnion.mpr (w.cover (F x)))
  -- telescope horizontally along each strip
  let x (r c d : I) := w.increment (horizontal F r) c d
  let u (s a b : I) := w.increment (vertical F s) a b
  have stripN (r s : ℕ) : x (t r) 0 (t s) * u (t s) (t r) (t (r+1)) =
      u 0 (t r) (t (r+1)) * x (t (r+1)) 0 (t s) := by
    induction s with
    | zero => simp [e, x]
    | succ s hs =>
      let r₀ := t r; let r₁ := t (r+1); let s₀ := t s; let s₁ := t (s+1)
      obtain ⟨i, hi⟩ := q r s
      change x r₀ 0 s₀ * u s₀ r₀ r₁ = u 0 r₀ r₁ * x r₁ 0 s₀ at hs
      have hsq : x r₀ s₀ s₁ * u s₁ r₀ r₁ = u s₀ r₀ r₁ * x r₁ s₀ s₁ :=
        w.increment_square _ (p (Nat.le_succ _)) (p (Nat.le_succ _)) i hi
      have hx (r : I) : x r 0 s₁ = x r 0 s₀ * x r s₀ s₁ := (w.split_increment _ _ _ _).symm
      change x r₀ 0 s₁ * u s₁ r₀ r₁ = u 0 r₀ r₁ * x r₁ 0 s₁
      rw [hx, hx, mul_assoc, hsq, ← mul_assoc, hs, mul_assoc]
  have en := hn n le_rfl
  have allN (r : ℕ) : x 0 0 1 * u 1 0 (t r) = u 0 0 (t r) * x (t r) 0 1 := by
    induction r with
    | zero => simp [e, u]
    | succ r h =>
      have hv (s : I) : u s 0 (t (r+1)) = u s 0 (t r) * u s (t r) (t (r+1)) :=
        (w.split_increment _ _ _ _).symm
      have hs := stripN r n
      rw [en] at hs
      rw [hv, hv, ← mul_assoc, h, mul_assoc, hs, mul_assoc]
  have hh := allN n
  rw [en] at hh
  exact hh

def integrate (p : Path x y) := w.increment p.toContinuousMap 0 1

@[simp] lemma integrate_refl (x : X) : w.integrate (Path.refl x) = 1 := w.constant _

lemma integrate_homotopic (p q : Path x y) (h : p.Homotopic q) : w.integrate p = w.integrate q := by
  rcases h with ⟨F⟩
  let r := F.toHomotopy.toContinuousMap
  have h₀ : horizontal r 0 = p.toContinuousMap := by ext t; exact F.map_zero_left t
  have h₁ : horizontal r 1 = q.toContinuousMap := by ext t; exact F.map_one_left t
  have u₀ : vertical r 0 = .const I x := by ext t; exact F.source t
  have u₁ : vertical r 1 = .const I y := by ext t; exact F.target t
  have hv := w.rectangle r
  rw [h₀, h₁, u₀, u₁, w.constant, w.constant, mul_one, one_mul] at hv
  exact hv

omit w in
lemma segmentPath_mono (h : a ≤ b) : Monotone (segmentPath a b) := by
  intro u v huv
  change (u : ℝ) ≤ v at huv; change (a : ℝ) ≤ b at h
  apply Subtype.coe_le_coe.mp
  rw [segmentPath_apply, segmentPath_apply, Icc.coe_convexComb, Icc.coe_convexComb]
  nlinarith

omit w in
def half : I := ⟨1/2, by constructor <;> norm_num⟩

omit w in
lemma trans_first_half (p : Path x y) (q : Path y z) :
    (p.trans q).toContinuousMap.comp (segmentPath 0 half).toContinuousMap = p.toContinuousMap := by
  ext t
  change (p.trans q) (segmentPath 0 half t) = p t
  have hh := (segmentPath_within (show (0 : I) ≤ half from bot_le) t).2
  change ((segmentPath 0 half t) : ℝ) ≤ 1/2 at hh
  rw [← Path.extend_extends', Path.extend_trans_of_le_half p q hh, segmentPath_apply,
    Icc.coe_convexComb]
  have he : (1-(t : ℝ))*((0 : I) : ℝ)+(t : ℝ)*(half : ℝ) = (t : ℝ)/2 := by dsimp [half]; ring
  rw [he, show 2*((t : ℝ)/2) = t by ring]
  exact Path.extend_extends' p t

omit w in
lemma trans_second_half (p : Path x y) (q : Path y z) :
    (p.trans q).toContinuousMap.comp (segmentPath half 1).toContinuousMap = q.toContinuousMap := by
  ext t
  change (p.trans q) (segmentPath half 1 t) = q t
  have hh := (segmentPath_within (show half ≤ (1 : I) from le_top) t).1
  change 1/2 ≤ ((segmentPath half 1 t) : ℝ) at hh
  rw [← Path.extend_extends', Path.extend_trans_of_half_le p q hh, segmentPath_apply,
    Icc.coe_convexComb]
  have he : (1-(t : ℝ))*(half : ℝ)+(t : ℝ)*((1 : I) : ℝ) = (1+(t : ℝ))/2 := by dsimp [half]; ring
  rw [he, show 2*((1+(t : ℝ))/2)-1 = t by ring]
  exact Path.extend_extends' q t

lemma integrate_trans (p : Path x y) (q : Path y z) :
    w.integrate (p.trans q) = w.integrate p * w.integrate q := by
  have seg (a b : I) (h : a ≤ b) (r : C(I, X)) : w.increment r a b =
        w.increment (r.comp (segmentPath a b).toContinuousMap) 0 1 := by
    rw [w.reparam r _ (segmentPath_mono h)]; simp
  unfold integrate
  rw [← w.split_increment (p.trans q).toContinuousMap 0 half 1,
    seg 0 half bot_le (p.trans q).toContinuousMap, seg half 1 le_top (p.trans q).toContinuousMap,
    trans_first_half, trans_second_half]

def gluedTransport : Transport X G := .mkPath (fun p => w.integrate p) w.integrate_refl
  (fun p q => w.integrate_trans p q) (fun p q => w.integrate_homotopic p q)

lemma pull_gluedTransport (i) : w.gluedTransport.pull (into (U i)) = T i := by
  apply Transport.ext_path
  intro a b p
  rw [Transport.path_pull]
  let l := p.map (into (U i)).continuous
  have hm : MapsTo l.toContinuousMap (Icc 0 1) (U i) := fun t _ => (p t).property
  change w.increment l.toContinuousMap 0 1 = (T i).path p
  rw [w.increment_on_chart _ (show (0 : I) ≤ 1 from zero_le_one) i hm]
  unfold Transport.subpathValue
  apply (T i).path_congr
  intro t; apply Subtype.ext
  change (p (segmentPath 0 1 t)).val = (p t).val
  simp

omit w in
-- parallel along p for local transports extends path values of any global transport
lemma parallel_global (S : Transport X G) (h : ∀ i, S.pull (into (U i)) = T i)
    (p : C(I, X)) : Parallel T p (fun t => (S.pull p).path (segmentPath 0 t)) 1 := by
  intro i a b hab _ hm
  rw [← h i, Transport.subpathValue_pull, ← Transport.path_trans];
  exact Transport.path_homotopic _ (SimplyConnectedSpace.paths_homotopic _ _)

theorem unique_gluing (S : Transport X G) (h : ∀ i, S.pull (into (U i)) = T i) :
    w.gluedTransport = S := by
  apply Transport.ext_path
  intro a b p
  let q := p.toContinuousMap
  have e : w.prefixVal q 0 = (S.pull q).path (segmentPath 0 0) := by
    rw [w.prefix_zero q, ← (S.pull q).path_refl 0]
    apply Transport.path_homotopic
    apply SimplyConnectedSpace.paths_homotopic
  change w.increment q 0 1 = S.path p
  rw [zero_increment, Parallel.uniqueOn w.isOpen w.cover (w.parallel q)
    (parallel_global S h q) 1 le_rfl e, Transport.path_pull]
  apply Transport.path_congr
  intro t; change p (segmentPath 0 1 t) = _; simp

/-- Group-valued transport descent, no connectivity assumptions on the open covering pieces
or overlaps. -/
theorem descent : ∃! S : Transport X G, ∀ i, S.pull (into (U i)) = T i :=
  ⟨w.gluedTransport, w.pull_gluedTransport, fun _ h => (w.unique_gluing _ h).symm⟩

end TransportCover
end
end AlgebraicTopology.VanKampen

end

end OAI
