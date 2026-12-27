module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum

/-!
# Binary sum of local slots
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace BSD.BinSum

variable {X Y : C} (s : BinSum X Y)

theorem nsmul_map_id (n : ℕ) :
    s.map s (n • 𝟙 X) (n • 𝟙 Y) = n • 𝟙 s.pt := by
  apply s.hom_ext <;> simp

/-- Binary sum of complete filtrations is complete. -/
theorem fill {U : ℕ → Subobject X} {V : ℕ → Subobject Y}
    (h : Fill U) (k : Fill V) :
    Fill (fun n => s.subobj (U n) (V n)) := by
  have anti : Antitone (fun n => s.subobj (U n) (V n)) :=
    fun _ _ le => s.subobj_mono (h.anti le) (k.anti le)
  refine Fill.of_lift anti ?_ ?_
  · intro A f g e
    apply s.hom_ext
    · refine h.hom_ext fun n => ?_
      rw [assoc, assoc, ← (s.mapsTo_fst _ (V n)).proj_quot, ← assoc, e, assoc]
    refine k.hom_ext fun n => ?_
    rw [assoc, assoc, ← (s.mapsTo_snd (U n) _).proj_quot, ← assoc, e, assoc]
  intro A f hf
  obtain ⟨x, hx⟩ := h.transfer anti _ (fun j => ⟨j, s.mapsTo_fst ..⟩) f hf
  obtain ⟨y, hy⟩ := k.transfer anti _ (fun j => ⟨j, s.mapsTo_snd ..⟩) f hf
  refine ⟨s.lift x y, fun n => ?_⟩
  rw [s.quotSum_proj, lift_map, hx (i := n) (s.mapsTo_fst ..), hy (i := n) (s.mapsTo_snd ..)]
  exact (s.quotSum (U n) (V n)).lift_fst_snd (f n)

open SharedCat.Adic

theorem iter_map (f : X ⟶ X) (g : Y ⟶ Y) (n : ℕ) :
    iter (s.map s f g) n = s.map s (iter f n) (iter g n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iter_succ, ih, s.map_map, iter_succ, iter_succ]

theorem adic_tf {p : ℕ} (h : TF p X) (k : TF p Y) : TF p s.pt := by
  unfold TF
  rw [← s.nsmul_map_id, map_mono_iff]
  exact ⟨h,k⟩

theorem adic_complete [HasLimitsOfShape ℕᵒᵖ C] {p : ℕ}
    (h : Complete p X) (k : Complete p Y) : Complete p s.pt := by
  have := h.isIso
  have := k.isIso
  let t : BinSum (Hat p X) (Hat p Y) := s.image (Hat.functor p)
  have eq : (ι p s.pt : s.pt ⟶ t.pt) = s.map t (ι p X) (ι p Y) := by
    apply s.hom_ext'
    · exact (Hat.ι_map _ _).symm.trans (s.inl_map t ..).symm
    · exact (Hat.ι_map _ _).symm.trans (s.inr_map t ..).symm
  unfold Complete
  rw [eq]
  exact inferInstanceAs (IsIso (s.map t (ι p X) (ι p Y)))

end BSD.BinSum

namespace BSD.P4.Local

variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes}
variable {G G' H H' : C} {g : G ⟶ H} {g' : G' ⟶ H'}

/-- Binary sum of slots. -/
@[simps -isSimp]
def Slot.sum (A : Slot p H) (A' : Slot p H') (s : BinSum H H') : Slot p s.pt where
  U r t := s.subobj (A.U r t) (A'.U r t)
  mono le t := s.subobj_mono (A.mono le t) (A'.mono le t)
  anti r := fun _ _ le => s.subobj_mono (A.anti r le) (A'.anti r le)
  x n := s.map s (A.x n) (A'.x n)
  x_zero := by simp
  x_add n m := by rw [A.x_add, A'.x_add, s.map_map]
  x_iso _ := inferInstance
  push_x_le n r t := by
    rw [s.push_map]
    exact s.subobj_mono (A.push_x_le ..) (A'.push_x_le ..)
  le_push_x n r t := by
    rw [s.push_map]
    exact s.subobj_mono (A.le_push_x ..) (A'.le_push_x ..)
  height := max A.height A'.height
  step n t := by
    rw [← s.nsmul_map_id, ← s.map_sub, s.iter_map, s.mapsTo_map]
    exact ⟨A.step_of_le n t (le_max_left ..), A'.step_of_le n t (le_max_right ..)⟩
  tf := s.adic_tf A.tf A'.tf
  complete := s.adic_complete A.complete A'.complete
  quot_tf r t := (s.quotSum ..).adic_tf (A.quot_tf r t) (A'.quot_tf r t)
  quot_complete r t := (s.quotSum ..).adic_complete (A.quot_complete r t) (A'.quot_complete r t)
  fill r := s.fill (A.fill r) (A'.fill r)

namespace Patch

variable {A : Slot p H} {A' : Slot p H'}
  (P : Patch A g) (P' : Patch A' g')
  (s : BinSum H H') (t : BinSum G G')
  (u : ∀ r, BinSum (P.X r) (P'.X r))

/-- Binary sum of patches. -/
@[instance_reducible, simps -isSimp]
def sum : Patch (A.sum A' s) (t.map s g g') where
  X r := (u r).pt
  emb r := (u r).map t (P.emb r) (P'.emb r)
  mono r := ((u r).map_mono_iff t ..).mpr ⟨P.mono _, P'.mono _⟩
  range r := by
    rw [BinSum.imageSubobject_map, Slot.sum_U, s.pull_map, P.range, P'.range]
  epi r d := by
    rw [Slot.sum_U, s.quotSum_proj, t.map_map, t.map_epi_iff]
    exact ⟨P.epi .., P'.epi ..⟩

lemma sum_loc (r : ℝ) :
    (P.sum P' s t u).loc r =
      (u r).map (s.subSum (A.U r 0) (A'.U r 0)) (P.loc r) (P'.loc r) := by
  rw [← cancel_mono ((A.sum A' s).U r 0).arrow, loc_arrow]
  change (u r).map _ _ _ ≫ _ = _ ≫ (s.subobj (A.U r 0) (A'.U r 0)).arrow
  rw [s.subSum_arrow, (u r).map_map, (u r).map_map, P.loc_arrow, P'.loc_arrow]

lemma sum_inc {r r' : ℝ} (le : r ≤ r') :
    (P.sum P' s t u).inc le = (u r).map (u r') (P.inc le) (P'.inc le) := by
  rw [← cancel_mono ((P.sum P' s t u).emb r'), inc_emb, sum_emb, sum_emb]
  rw [(u r).map_map, P.inc_emb, P'.inc_emb]

end Patch
end BSD.P4.Local

end OAI.NumberTheory.BirchSwinnertonDyer
