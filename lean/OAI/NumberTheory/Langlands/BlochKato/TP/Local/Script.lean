module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Stalk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Wick

/-!
# Wick scripts: a common net of approximants for calibrated actions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local
namespace Stalks

open Filter Topology Patching

variable {p : ℕ} [Fact p.Prime] (S : Stalks p)

abbrev Index (p : ℕ) [Fact p.Prime] := ℕ × Finset (Set (Ray p))
abbrev Depth := {d : ℝ // 0 ≤ d}
def depth (i : Index p) : Depth := ⟨i.1, Nat.cast_nonneg _⟩

lemma patch_exists (f : Tone p) (i : Index p) :
    ∃ a ∈ ScriptWord.uses p (Set.Ioi i.1),
      (S.patch (depth i)).Fits (fun x => S.σ _ x) i.2 f a :=
  ray_patch _ _ _ (S.separates _ _) (S.localize _ _) _ _

def play (f : Tone p) (i : Index p) := (S.patch_exists f i).choose

lemma plays (f : Tone p) (i : Index p) :
    S.play f i ∈ ScriptWord.uses p (Set.Ioi i.1) :=
  (S.patch_exists f i).choose_spec.1

lemma fresh (m : ℕ) :
    ∀ᶠ i in atTop, ∀ f, S.play f i ∈ ScriptWord.uses p (Set.Ioi m) := by
  filter_upwards [eventually_ge_atTop (α := Index p) (m, ∅)] with i hi f
  exact ScriptWord.uses_mono (Set.Ioi_subset_Ioi hi.1) (S.plays f i)

variable (d : Depth)

def pi : Tone p →+* (∀ x, (S.patch d).germ x) :=
  RingHom.pi fun x => (S.σ d x).comp (Steps.eval x)

lemma pi_apply (f : Tone p) (x : Ray p) : S.pi d f x = S.σ d x (f x) := rfl

lemma near (f : Tone p) :
    (S.patch d).Near Ray.seam atTop (S.play f) (S.pi d f) := by
  refine ray_near _ (fun x => S.σ d x) f _ ?_
  intro s
  obtain ⟨m,hm⟩ := exists_nat_gt d.val
  filter_upwards [eventually_ge_atTop (α := Index p) (m,s)] with i hi K hK hs x hx
  have h : d ≤ depth i := hm.le.trans (Nat.cast_le.mpr hi.1)
  exact S.persist h _ _ _ ((S.patch_exists f i).choose_spec.2 K (hi.2 hK) hs x hx)

variable {C : Type*} [Ring C] [MetricSpace C]

structure Allows (p : ℕ) [Fact p.Prime] (d : Depth) (φ : ScriptWord p →+* C) : Prop where
  sees (a) : φ a ≠ 0 → a.Visible d.1
  packed : Packed C

lemma allows {φ : ScriptWord p →+* C} (h : Allows p d φ) :
    (S.patch d).Works φ where
  sep _ _ h := by
    obtain ⟨a,-,e⟩ := S.separates d 0 h
    exact ⟨a,trivial,e⟩
  factors {a b} k := by
    rw [← sub_eq_zero, ← map_sub]
    by_contra e
    exact S.detects d (a-b) (fun x => by rw [map_sub,k x,sub_self]) (h.sees _ e)
  pack := h.packed

def gap (J : JumpData p) (U : Sector p) : Prop := ∀ x ∈ U, J.Good d.1 x

variable [IsTopologicalRing C] [IsUniformAddGroup C] [CompleteSpace C]

theorem calibrate {φ : ScriptWord p →+* C} (h : Allows p d φ) :
    ∃ σ : Tone p →+* C,
      (∀ f, Tendsto (fun i => φ (S.play f i)) atTop (𝓝 (σ f))) ∧
      (∀ U : Spot p, σ (Light.red U.sector.ind) = φ (ScriptWord.bit U)) ∧
      (∀ J U, gap d J U →
        σ (Light.red U.ind) * φ (J.left ScriptWord.pen) =
          σ (Light.red (U.ind * Light.teich J.value)) * φ (J.right ScriptWord.pen)) := by
  classical
  have H := S.allows d h
  obtain ⟨σ,t⟩ := H.realize (S.pi d) _ (S.near d)
  refine ⟨σ,t,?_,?_⟩
  · intro U
    have e : S.pi d (Light.red U.sector.ind) = (S.patch d).sectionOf (ScriptWord.bit U) := by
      funext x
      change _ = (S.patch d).at_ x _
      rw [S.bit d x U,pi_apply, Light.red_apply]
      simp only [Sector.ind_apply, Spot.mem_sector]
      split <;> simp
    apply H.eq (S.near d _) _ (t _) tendsto_const_nhds
    rw [e]
    exact .const _
  · intro J U hg
    have e :
        S.pi d (Light.red U.ind) * (S.patch d).sectionOf (J.left ScriptWord.pen) =
          S.pi d (Light.red (U.ind * Light.teich J.value)) *
            (S.patch d).sectionOf (J.right ScriptWord.pen) := by
      funext x
      rw [map_mul, Light.red_teich]
      simp only [Pi.mul_apply, pi_apply, Steps.constant_apply, map_mul,
        Light.red_apply, Sector.ind_apply]
      split
      next hx => simp; exact S.jump d x J (hg x hx)
      next => simp

    have l := (S.near d (Light.red U.ind)).mul (.const (J.left ScriptWord.pen))
    rw [e] at l
    apply H.eq l ((S.near d _).mul (.const _))
    · simp only [map_mul φ]
      exact (t _).mul tendsto_const_nhds
    · simp only [map_mul φ]
      exact (t _).mul tendsto_const_nhds

abbrev Ix (p : ℕ) [Fact p.Prime] := ℕ × Index p

abbrev filter (p : ℕ) [Fact p.Prime] : Filter (Ix p) := atTop.curry atTop

instance : (filter p).NeBot := by
  rw [← frequently_true_iff_neBot]
  rw [frequently_curry_iff]
  simp
  infer_instance

def script (f : Light p) (i : Ix p) : ScriptWord p :=
  wickGhost S.play (Light.toWitt f) i.1 i.2

lemma script_fresh (m : ℕ) :
    ∀ᶠ i in filter p, ∀ f, S.script f i ∈ ScriptWord.uses p (Set.Ioi m) := by
  change ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ f, S.script f (k,i) ∈ _
  refine Eventually.of_forall fun k => ?_
  filter_upwards [S.fresh m] with i hi f
  unfold script wickGhost
  apply sum_mem
  intro j _
  exact mul_mem (pow_mem (hi _) _) (pow_mem (natCast_mem _ _) _)

variable {B : Type*} [Ring B] [MetricSpace B]

/-- Distant markers commute. Spot bits idempotent. -/
structure Air (φ : ScriptWord p →+* B) : Prop where
  comm (a) : ∃ n, ∀ b ∈ ScriptWord.uses p (Set.Ioi n), Commute (φ a) (φ b)
  idem (U) : IsIdempotentElem (φ (ScriptWord.bit U))

structure Glows (φ : ScriptWord p →+* B) (τ : Light p →+* B) : Prop where
  tends (f) : Tendsto (fun i => φ (S.script f i)) (filter p) (𝓝 (τ f))
  spot (U : Spot p) : τ U.sector.ind = φ (ScriptWord.bit U)

variable [IsTopologicalRing B]

lemma comm_of_air {φ : ScriptWord p →+* B} (κ : Air φ) (a)
    (f : Light p) {y : B} (hy : Tendsto (fun i => φ (S.script f i)) (filter p) (𝓝 y)) :
    Commute (φ a) y := by
  obtain ⟨n,hn⟩ := κ.comm a
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.mul hy)
    (hy.mul tendsto_const_nhds)
    ((S.script_fresh n).mono (fun _ h => hn _ (h f)))

variable [CompleteSpace B]

/-- Calibrated scalar action on a layer, by Witt lifting from residue.
Assume complete rank metrics with packing on residue and Frobenius gain. -/
theorem shine (φ : ScriptWord p →+* B) (κ : Air φ)
    (r : B →+* C) (hr : Continuous r)
    (h : Allows p d (r.comp φ))
    (m : ℕ) (gain : WickGain r (p ^ m)) (n : ℕ) (hp : (p : B) ^ (n+1) = 0) :
    ∃ τ : Light p →+* B, S.Glows φ τ ∧
      (∀ J U, gap d J U →
        r (τ U.ind * φ (J.left ScriptWord.pen)) =
          r (τ (U.ind * Light.teich J.value) * φ (J.right ScriptWord.pen))) := by
  obtain ⟨σ,t,e,jump⟩ := S.calibrate d h
  obtain ⟨g,lg,tg⟩ := wick r hr m gain n hp σ (fun f i => φ (S.play f i)) t (by
    intro x y i
    obtain ⟨m,k⟩ := κ.comm (S.play x i)
    filter_upwards [S.fresh m] with _ h
    exact k _ (h y))
  let τ := g.comp Light.toWitt
  have hpc : (p : C) = 0 := by
    rw [← map_natCast σ, CharP.cast_eq_zero, map_zero]
  have rτ (x) : r (τ x) = σ (Light.red x) := by
    let j := Light.viaRed (r.comp τ) hpc
    have h (x) : j (Light.red x) = r (τ x) := Light.viaRed_red ..
    rw [← h]
    generalize Light.red x = y
    rw [← Light.red_lift y,h,Light.red_lift]
    rw [RingHom.comp_apply, Light.witt_lift, lg]

  have tend (x) : Tendsto (fun i => φ (S.script x i)) (filter p) (𝓝 (τ x)) := by
    intro U hU
    change ∀ᶠ k in atTop, ∀ᶠ i in atTop, φ (S.script x (k,i)) ∈ U
    filter_upwards [tg (Light.toWitt x)] with k hk
    filter_upwards [hk hU] with i hi
    change wickGhost (fun f i => φ (S.play f i)) _ _ _ ∈ U at hi
    simpa only [script,wickGhost,map_sum,map_mul,map_pow,map_natCast] using hi
  refine ⟨τ,⟨tend,?_⟩,?_⟩
  · intro U
    have z := gain.eq (S.comm_of_air κ (ScriptWord.bit U) _ (tend U.sector.ind)).symm
      ((rτ _).trans (e U))
    have i : IsIdempotentElem (τ U.sector.ind) := IsIdempotentElem.map U.sector.ind_mul_self τ
    have : p^m ≠ 0 := pow_ne_zero m (Fact.out (p := p.Prime)).ne_zero
    rwa [i.pow_eq this,(κ.idem _).pow_eq this] at z
  · intro J U hg
    rw [map_mul,map_mul,rτ,rτ]
    exact jump _ _ hg

end Stalks

variable {p : ℕ} [Fact p.Prime]

namespace ScriptWord

theorem induction_uses {s : Set ℕ} {P : ScriptWord p → Prop}
    (unit : P 1)
    (spot : ∀ U, P (bit U))
    (mark : ∀ i ∈ s, ∀ n, P (pen i n))
    (sub : ∀ x y, P x → P y → P (x - y))
    (mul : ∀ x y, P x → P y → P (x * y))
    {a} (ha : a ∈ uses p s) : P a := by
  have z : P 0 := sub_self (1 : ScriptWord p) ▸ sub _ _ unit unit
  have neg x (hx : P x) : P (-x) := zero_sub x ▸ sub _ _ z hx
  let R : Subring (ScriptWord p) :=
    { carrier := {x | P x}
      zero_mem' := z
      one_mem' := unit
      neg_mem' := neg _
      mul_mem' := mul _ _
      add_mem' := fun {x y} hx hy => sub_neg_eq_add x y ▸ sub _ _ hx (neg _ hy) }
  exact uses_le (B := R) spot mark ha

theorem induction_word {P : ScriptWord p → Prop}
    (unit : P 1)
    (spot : ∀ U, P (bit U))
    (mark : ∀ i n, P (pen i n))
    (sub : ∀ x y, P x → P y → P (x - y))
    (mul : ∀ x y, P x → P y → P (x * y))
    (a) : P a := by
  obtain ⟨m,ha⟩ := exists_level a
  exact induction_uses unit spot (fun i _ => mark i) sub mul ha

variable {B : Type*} [Ring B] (φ : ScriptWord p →+* B)

lemma commutes (z : B) {s}
    (spot : ∀ U, Commute z (φ (bit U)))
    (mark : ∀ i ∈ s, ∀ n, Commute z (φ (pen i n)))
    {a} (ha : a ∈ uses p s) : Commute z (φ a) := by
  refine induction_uses (P := fun x => Commute z (φ x)) ?_ spot mark ?_ ?_ ha
  · rw [map_one]
    exact Commute.one_right _
  · exact fun _ _ hx hy => by rw [map_sub]; exact hx.sub_right hy
  · exact fun _ _ hx hy => by rw [map_mul]; exact hx.mul_right hy

lemma air (idem : ∀ U, IsIdempotentElem (φ (bit U)))
    (spots : ∀ U V, Commute (φ (bit U)) (φ (bit V)))
    (bits : ∀ U i n, Commute (φ (bit U)) (φ (pen i n)))
    (pens : ∀ i j, i ≠ j → ∀ m n, Commute (φ (pen i m)) (φ (pen j n))) :
    Stalks.Air φ := by
  refine ⟨fun a => ?_,idem⟩
  obtain ⟨n,ha⟩ := exists_level a
  refine ⟨n,fun b hb => commutes φ _ ?_ ?_ hb⟩
  · intro U
    exact (commutes φ _ (spots U) (fun i _ => bits U i) ha).symm
  · intro j hj m
    exact (commutes φ _ (fun U => (bits U _ _).symm) (fun i hi _ =>
      pens j i (ne_of_gt (lt_of_le_of_lt hi hj)) _ _) ha).symm

end ScriptWord

/-- A disjoint-gluable property failing globally also fails near some face. -/
theorem Spot.fails (P : Spot p → Prop)
    (bot : P ⊥)
    (down : ∀ U V, V ≤ U → P U → P V)
    (join : ∀ U V, Disjoint U V → P U → P V → P (U ⊔ V))
    (top : ¬ P ⊤) :
    ∃ w : Face p, ∀ U : Spot p, w ∈ U → ¬ P U := by
  classical
  by_contra! e
  choose U e h using e
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun w => (U w : Set (Face p))) (by
    intro w
    obtain ⟨K,k⟩ := (U w).step
    change GField at K
    rw [isOpen_iff_mem_nhds]
    intro v hv
    exact (v.eventually_loc K).mono fun v' h => (k h.symm).mp hv)
      (fun w _ => Set.mem_iUnion.mpr ⟨w,e w⟩)
  have : ⊤ ≤ s.sup U := by
    intro w _
    obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ w))
    exact Finset.le_sup (f := U) hx h
  refine top (down _ _ this ?_)
  clear hs this
  induction s using Finset.induction_on with
  | empty => simpa using bot
  | @insert w s _ ih =>
    rw [Finset.sup_insert, ← sup_sdiff_self_right]
    exact join _ _ disjoint_sdiff_self_right (h w) (down _ _ sdiff_le ih)

namespace ScriptWord

universe u

theorem around (w : Face p) (a : ScriptWord p) :
    ∃ U : Spot p, w ∈ U ∧
      ∀ {B : Type u} [Ring B] (φ : ScriptWord p →+* B) (f : ℕ → Nib Intpt → B),
        (∀ V, U ≤ V → φ (bit V) = 1) →
        (∀ V, U ≤ Vᶜ → φ (bit V) = 0) →
        (∀ i m, φ (pen i m) = f i m) →
        φ a = localEval w f a := by
  classical
  induction a using induction_word with
  | unit =>
    exact ⟨⊤,trivial,fun _ _ _ _ _ => by simp⟩
  | spot U =>
    by_cases h : w ∈ U
    · exact ⟨U,h,fun _ _ e _ _ => by rw [localEval_bit, ite_eq_left h, e _ le_rfl]⟩
    · exact ⟨Uᶜ,h,fun _ _ _ e _ => by rw [localEval_bit, ite_eq_right h, e _ le_rfl]⟩
  | mark i m =>
    exact ⟨⊤,trivial,fun _ _ _ _ e => by rw [localEval_pen,e]⟩
  | sub x y ih jh | mul x y ih jh =>
    obtain ⟨U,hU,k⟩ := ih
    obtain ⟨V,hV,l⟩ := jh
    refine ⟨U ⊓ V,⟨hU,hV⟩,fun φ f e z p => ?_⟩
    simp [k φ f (fun _ h => e _ (inf_le_left.trans h)) (fun _ h => z _ (inf_le_left.trans h)) p,
      l φ f (fun _ h => e _ (inf_le_right.trans h)) (fun _ h => z _ (inf_le_right.trans h)) p]
