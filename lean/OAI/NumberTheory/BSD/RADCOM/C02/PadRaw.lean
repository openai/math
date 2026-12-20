module
public import OAI.NumberTheory.BSD.RADCOM.C02.Padding
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Raw

/-!
# Padding the packet data
-/

public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Padding

open OAI.NumberTheory.HeckeWeil AR Ent G Tape OAI.NumberTheory.RankCircuits Witt

section

variable {F : NF} {M : WeightPlan} {G : Frame} {r : Recode (frame M.scale) G}
  {W V : Web G} (e : Emb W V)
  {c : ∀ A : Reg M.scale, ℝ → W (r A)}
  {d : ∀ A : Reg M.scale, ℝ → V (r A)}

private lemma emits {A B} {x : W (r A)} {f : Value A B} {y : W (r B)}
    (h : Emits r x f y) : Emits r (e x) f (e y) := by
  rw [Emits, ← e.ten, ← e.act, h]

variable (h : ∀ A t, e (c A t) = d A t)

private def push {p} (m : ModelMaps p r c) : ModelMaps p r d where
  send x := e (m.send x)
  dist_send x y := by rw [e.dist, m.dist_send]
  center x := (e.center _).mpr (m.center x)
  prod x y := by rw [m.prod, e.act, e.ten]
  pull D _ g y := by rw [← e.act, m.pull]
  scalar D _ ht := by rw [m.scalar D ht, h]

private lemma meets_push {R : Request F M} {N : Modulus} {v : FinPlace F}
    {m : ModelMaps v.1 r c} {x}
    (hx : Meets R N v m x) : Meets R N v (push e h m) (fun t => e (x t)) where
  emits_zero ht := by
    rw [← e.zero]
    exact emits e (hx.emits_zero ht)
  emits_box ht hb := emits e (hx.emits_box ht hb)

end

theorem raw {F : NF} {M : WeightPlan} {C : ℝ} {A : Finset Nat.Primes}
    {S : Stage (localWeight F A)} {a : Anchored M.scale S}
    (h : Raw F M C A id a) :
    Raw F M C A Subtype.val
      (anchors (active := fun v => v.1 ∈ A) (weight_pos F) a) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨fun v => push _ (embed_loc (weight_pos F) a v) (m v), ?_⟩
  intro R w
  obtain ⟨N, hw, x, cx, sz, bd, meets⟩ := hm R w
  refine ⟨N, hw, x, cx, sz, bd, fun v => ?_⟩
  simp only [← embed_R (weight_pos F) S v]
  exact meets_push _ _ (meets v)

end OAI.NumberTheory.BSD.RADCOM.C02.Padding
