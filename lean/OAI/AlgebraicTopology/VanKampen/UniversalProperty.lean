module

public import OAI.AlgebraicTopology.VanKampen.StarCover

namespace OAI

@[expose] public section

/-!
# Van Kampen for the star cover
-/
noncomputable section
namespace AlgebraicTopology.VanKampen.StarCover

open Set
open MulAut (conj)
variable {X ι κ G : Type*} [TopologicalSpace X] [Group G]
variable (P : StarCover ι κ X)

-- Useful transports without coercion/cast trouble
lemma mapBasedLoops_val {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (T : Transport Y G) (f : C(X, Y)) (a : Arrow y (f x)) (p : Loops X x) :
    T.loops y (mapBasedLoops f a p) = conj (T.val a) ((T.pull f).loops x p) := by simp [mul_assoc]

lemma fromU_val (T : Transport X G) (p : P.CenterGroup) : T.loops _ (P.fromU p) =
    (T.pull (into P.U)).loops _ p := by unfold fromU; erw [mapBasedLoops_val]; simp

lemma fromV_val (T : Transport X G) (i) (p : P.SideGroup i) : T.loops _ (P.fromV i p) =
    conj (T.val (P.connectingPath i P.preferred)) ((T.pull (into (P.V i))).loops _ p) :=
  mapBasedLoops_val ..

set_option backward.isDefEq.respectTransparency false in
lemma connectingPath_val (T : Transport X G) (i j) : T.val (P.connectingPath i j) =
    (T.pull (into P.U)).val (P.leftPath i j) * ((T.pull (into (P.V i))).val (P.rightPath i j))⁻¹ := by
  unfold connectingPath; simp

lemma stableLetter_val (T : Transport X G) (i j) : T.loops _ (P.stableLetter i j) =
    T.val (P.connectingPath i j) * (T.val (P.connectingPath i P.preferred))⁻¹ := by simp [stableLetter]

lemma pull_overlap_eq (T : Transport X G) (i j) :
    ((T.pull (into P.U)).pull (P.leftInclusion i j)) = ((T.pull (into (P.V i))).pull (P.rightInclusion i j)) := by
  rw [← T.pull_comp, ← T.pull_comp]; rfl

lemma extendGauge (i) (K : ∀ j, P.E i j → G) :
    ∃ k : P.V i → G, ∀ j, k ∘ P.rightInclusion i j = K j := by
  classical
  suffices ∀ x : P.V i, ∃ k : G, ∀ j (w : P.E i j), (P.rightInclusion i j) w = x → k = K j w by
    choose k hk using this
    exact ⟨k, fun j => funext fun x => hk _ j x rfl⟩
  intro x
  by_cases h : ∃ j, x.val ∈ P.E i j
  · obtain ⟨j, h⟩ := h
    refine ⟨K j ⟨x.val, h⟩, fun j' w e => ?_⟩
    subst x
    obtain rfl : j = j' := P.overlap_unique h w.property
    rfl
  · exact ⟨1, fun j w e => (h ⟨j, e ▸ w.property⟩).elim⟩

variable {P}

/-- Maps on pieces and free choices of the cycle generators, compatible on overlaps as indicated.
Elements of the eventual ambient group multiply in traversal order. -/
def Compatible (P : StarCover ι κ X) (f : P.CenterGroup →* G) (g : ∀ i, P.SideGroup i →* G)
    (l : ι → κ → G) :=
  (∀ i, l i P.preferred = 1) ∧ ∀ i j p, f (P.left i j p) = conj (l i j) (g i (P.right i j p))

/-- Main extension argument. Assumes the based data on the open cover. -/
lemma pullFamily {S : Transport P.U G} {T : ∀ i, Transport (P.V i) G}
    {l : ι → κ → G} (h : P.Compatible (S.loops P.center) (fun i => (T i).loops (P.sideBasepoint i)) l) :
    ∃ R : Transport X G,
      (R.loops P.basepoint).comp P.fromU = S.loops P.center ∧
      (∀ i, (R.loops P.basepoint).comp (P.fromV i) = (T i).loops (P.sideBasepoint i)) ∧
      ∀ i j, R.loops P.basepoint (P.stableLetter i j) = l i j := by
  classical
  let b (i : ι) (j : κ) := (S.val (P.leftPath i j))⁻¹ * l i j * (T i).val (P.rightPath i j)
  have gaugeable (i j) : ∃ k, S.pull (P.leftInclusion i j) = ((T i).pull (P.rightInclusion i j)).gauge k ∧
      k (P.overlapBasepoint i j) = b i j := by
    apply Transport.exists_gauge
    intro p
    have hh : conj (S.val (P.leftPath i j)) ((S.pull (P.leftInclusion i j)).loops _ (toLoop p)) =
        conj (l i j) (conj ((T i).val (P.rightPath i j)) (((T i).pull (P.rightInclusion i j)).loops _ (toLoop p))) :=
      (mapBasedLoops_val ..).symm.trans ((h.2 i j (toLoop p)).trans (congrArg _ (mapBasedLoops_val ..)))
    -- expand conj, cancel
    simp only [Transport.loops_apply, toPathClass_toLoop, MulAut.conj_apply] at hh
    let A := S.val (P.leftPath i j)
    calc
      _ = A⁻¹ * (S.val (P.leftPath i j) * (S.pull (P.leftInclusion i j)).val p * (S.val (P.leftPath i j))⁻¹) * A := by
        unfold A; group
      _ = _ := by rw [hh]; dsimp only [b, A]; group
  choose K HK ek using gaugeable
  choose k hk using fun i => P.extendGauge i (K i)
  let A (i : ι) := (T i).gauge (k i)
  have w : P.AgreesOnOverlaps S A := by
    intro i j; rw [HK]; unfold A; rw [Transport.pull_gauge, hk]
  obtain ⟨R, hR,-⟩ := (P.grid _ _ w).descent
  have hu : R.pull (into P.U) = S := hR none
  have hv : ∀ i, R.pull (into (P.V i)) = A i := fun i => hR (some i)
  have val (i j) : R.val (P.connectingPath i j) = l i j * (k i (P.sideBasepoint i))⁻¹ := by
    rw [P.connectingPath_val, hu, hv]
    have eq : k i (Set.inclusion (P.overlap_subset_right i j) (P.overlapBasepoint i j)) = b i j :=
      (congrFun (hk i j) (P.overlapBasepoint i j)).trans (ek i j)
    rw [show (A i).val (P.rightPath i j) = _ from Transport.gauge_val (T i) (k i) (P.rightPath i j), eq]
    unfold b; group
  have preferred (i) : R.val (P.connectingPath i P.preferred) = (k i (P.sideBasepoint i))⁻¹ := by rw [val, h.1, one_mul]
  refine ⟨R,?_,?_,?_⟩
  · ext; rw [MonoidHom.comp_apply, P.fromU_val, hu]
  · intro i; ext p; rw [MonoidHom.comp_apply, P.fromV_val, hv, preferred]; simp [A, mul_assoc]
  · intro i j; rw [P.stableLetter_val, preferred, val]; group

lemma exists_lift {f : P.CenterGroup →* G} {g : ∀ i, P.SideGroup i →* G} {l : ι → κ → G}
    (h : P.Compatible f g l) :
    ∃ F : Loops X P.basepoint →* G,
      F.comp P.fromU = f ∧ (∀ i, F.comp (P.fromV i) = g i) ∧ ∀ i j, F (P.stableLetter i j) = l i j := by
  obtain ⟨R, hr, hg, hl⟩ := pullFamily (S := Transport.ofLoops f) (T := fun i => Transport.ofLoops (g i))
    (l := l) (by simpa only [Transport.loops_ofLoops] using h)
  exact ⟨_, by simpa only [Transport.loops_ofLoops] using hr,
    fun i => by simpa only [Transport.loops_ofLoops] using hg i, hl⟩

omit [Group G] in
lemma glueGauge {U : P.U → G} {V : ∀ i, P.V i → G}
    (h : ∀ i j, U ∘ P.leftInclusion i j = V i ∘ P.rightInclusion i j) :
    ∃ k : X → G, U = k ∘ into P.U ∧ ∀ i, V i = k ∘ into (P.V i) := by
  suffices ∀ x : X, ∃ k : G, (∀ u, into P.U u = x → U u = k) ∧
      ∀ i v, into (P.V i) v = x → V i v = k by
    choose k hu hv using this
    exact ⟨k, funext (fun x => hu _ x rfl), fun i => funext (fun x => hv _ i x rfl)⟩
  intro x
  classical
  by_cases hx : x ∈ P.U
  · refine ⟨U ⟨x, hx⟩, ?_, fun i v hv => ?_⟩
    · rintro u rfl; rfl
    · subst x
      obtain ⟨j, hj⟩ := P.common hx (show into (P.V i) v ∈ P.V i from v.property)
      exact (congrFun (h i j) ⟨_, hj⟩).symm
  · obtain ⟨i, hi⟩ := (P.cover x).resolve_left hx
    refine ⟨V i ⟨x, hi⟩, ?_,?_⟩
    · rintro u rfl; exact (hx u.property).elim
    rintro k v rfl
    obtain rfl : i = k := P.side_unique hi v.property
    rfl

lemma localLoops {S T : Transport X G}
    (u : (T.loops P.basepoint).comp P.fromU = (S.loops P.basepoint).comp P.fromU)
    (v : ∀ i, (T.loops P.basepoint).comp (P.fromV i) = (S.loops P.basepoint).comp (P.fromV i))
    (l : ∀ i j, T.loops P.basepoint (P.stableLetter i j) = S.loops P.basepoint (P.stableLetter i j)) :
    T.loops P.basepoint = S.loops P.basepoint := by
  classical
  obtain ⟨U, hU, eU⟩ : ∃ U, T.pull (into P.U) = (S.pull (into P.U)).gauge U ∧ U P.center = 1 := by
    apply Transport.exists_gauge
    intro p
    have h := DFunLike.congr_fun u (toLoop p)
    simp only [MonoidHom.comp_apply, P.fromU_val] at h
    simpa only [one_mul, inv_one, mul_one, Transport.loops_apply, toPathClass_toLoop] using h
  let r (i : ι) := P.connectingPath i P.preferred
  let b (i : ι) := (T.val (r i))⁻¹ * S.val (r i)
  have localV (i) : ∃ k, T.pull (into (P.V i)) = (S.pull (into (P.V i))).gauge k ∧
      k (P.sideBasepoint i) = b i := by
    apply Transport.exists_gauge
    intro p
    have h := DFunLike.congr_fun (v i) (toLoop p)
    simp only [MonoidHom.comp_apply, P.fromV_val, Transport.loops_apply,
      toPathClass_toLoop, MulAut.conj_apply] at h
    calc
      _ = (T.val (r i))⁻¹ * (T.val (P.connectingPath i P.preferred) * (T.pull (into (P.V i))).val p *
          (T.val (P.connectingPath i P.preferred))⁻¹) * T.val (r i) := by dsimp only [r]; group
      _ = _ := by rw [h]; dsimp only [b, r]; group
  choose V hV eV using localV
  have common (i j) : U ∘ P.leftInclusion i j = V i ∘ P.rightInclusion i j := by
    apply Transport.gauge_unique ((S.pull (into P.U)).pull (P.leftInclusion i j)) (P.overlapBasepoint i j)
    · let p := P.leftPath i j; let q := P.rightPath i j
      let u' := Set.inclusion (P.overlap_subset_left i j) (P.overlapBasepoint i j)
      let v' := Set.inclusion (P.overlap_subset_right i j) (P.overlapBasepoint i j)
      let x := (S.pull (into P.U)).val p
      let y := (S.pull (into (P.V i))).val q
      have hs : S.val (P.connectingPath i j) = x * y⁻¹ := P.connectingPath_val S i j
      have ht : T.val (P.connectingPath i j) = x * (U u')⁻¹ * (b i * y * (V i v')⁻¹)⁻¹ := by
        rw [P.connectingPath_val, hU, hV]; simp only [Transport.gauge_val, eU, eV, one_mul]; rfl
      have e := l i j
      rw [P.stableLetter_val, P.stableLetter_val] at e
      -- express T(arm) = S(arm) b^-1
      have g : x * (U u')⁻¹ * (b i * y * (V i v')⁻¹)⁻¹ = x * y⁻¹ * (b i)⁻¹ := by
        calc
          _ = T.val (P.connectingPath i j) * (T.val (P.connectingPath i P.preferred))⁻¹ * T.val (r i) := by
            rw [← ht]; dsimp only [r]; group
          _ = _ := by rw [e, hs]; dsimp only [b, r]; group
      change U u' = V i v'
      have gg := congrArg (fun z => U u' * x⁻¹ * z * b i * y) g
      group at gg
      exact gg.symm
    · rw [← Transport.pull_gauge, ← hU, P.pull_overlap_eq, hV,
        Transport.pull_gauge, P.pull_overlap_eq S]
  obtain ⟨k, uk, vk⟩ := glueGauge common
  have ho : k P.basepoint = 1 := by rw [uk] at eU; exact eU
  have hh : T = S.gauge k := by
    apply P.transports_agree
    · rw [hU, Transport.pull_gauge, uk]
    · intro i; rw [hV, Transport.pull_gauge, vk]
  ext p; rw [hh]; simp [ho]

theorem unique_lift {F L : Loops X P.basepoint →* G} (u : F.comp P.fromU = L.comp P.fromU)
    (v : ∀ i, F.comp (P.fromV i) = L.comp (P.fromV i))
    (l : ∀ i j, F (P.stableLetter i j) = L (P.stableLetter i j)) : F = L := by
  have := P.connected
  rw [← Transport.loops_ofLoops F, ← Transport.loops_ofLoops L] at *
  exact localLoops u v l

/-- **Van Kampen** for the based open cover with these choices of paths. -/
theorem mapping {f : P.CenterGroup →* G} {g : ∀ i, P.SideGroup i →* G} {l : ι → κ → G}
    (h : P.Compatible f g l) :
    ∃! F : Loops X P.basepoint →* G,
      F.comp P.fromU = f ∧ (∀ i, F.comp (P.fromV i) = g i) ∧ ∀ i j, F (P.stableLetter i j) = l i j := by
  obtain ⟨F, hf, hg, hl⟩ := exists_lift h
  exact ⟨F, ⟨hf, hg, hl⟩, fun _ ⟨a, b, c⟩ => unique_lift (a.trans hf.symm)
    (fun i => (b i).trans (hg i).symm) (fun i j => (c i j).trans (hl i j).symm)⟩

end AlgebraicTopology.VanKampen.StarCover

end

end

end OAI
