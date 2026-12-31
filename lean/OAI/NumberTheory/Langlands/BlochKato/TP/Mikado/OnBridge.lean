module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Count
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bridge

/-!
# The incidence kernel in the FIN bridge

The kernel argument of `Bridge.le_range` etc., here **retaining** the
incidence kernel K and expressing its map to target slots by an actual
isomorphism with exam on the source.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open FIN Function

variable {R : Type} [Ring R] {J : Hilt R} {b : Bridge J}

def shade (g : b.Rules) (s : b.Settled) : Shade J where
  vertex := b.read.comap b.a
  edge := b.obs.comap b.b
  send := by
    intro a ha
    change b.b (J.d a) ∈ b.obs
    rw [g.move]
    exact s.send _ ha
  forget := fun _ ha => g.zero _ ha
  ample := by rintro _ ⟨f,rfl⟩; exact g.ample f

namespace OnBridge

variable (g : b.Rules) (s : b.Settled)

local notation "S" => shade g s

lemma rep_eq (e : b.E) (a : J.A) :
    (S).vertex.mkQ (g.rep e) = (S).vertex.mkQ a ↔ b.a a - b.base e ∈ b.read := by
  rw [eq_comm,←sub_eq_zero, ←map_sub]
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change b.a _ ∈ b.read ↔ _
  rw [map_sub, ← b.read.add_mem_iff_left (g.rep_ok e), sub_add_sub_cancel]

lemma rep_ker (e) : (S).vertex.mkQ (g.rep e) ∈ (S).kernel := by
  rw [Shade.mem_kernel]
  change b.b (J.d _) ∈ b.obs
  rw [g.move]
  have h := s.send _ (g.rep_ok e)
  rw [map_sub,g.base_eq] at h
  exact (b.obs.sub_mem_iff_left (s.period _)).mp h

def listen : b.E →ₗ[R] (S).kernel where
  toFun e := ⟨_,rep_ker g s e⟩
  map_add' x y := by
    refine Subtype.ext ?_
    change (S).vertex.mkQ (g.rep (x+y)) = (S).vertex.mkQ _ + (S).vertex.mkQ _
    rw [←map_add, rep_eq, map_add, map_add, add_sub_add_comm]
    exact b.read.add_mem (g.rep_ok x) (g.rep_ok y)
  map_smul' t x := by
    refine Subtype.ext ?_
    change (S).vertex.mkQ (g.rep (t • x)) = t • (S).vertex.mkQ _
    rw [←map_smul, rep_eq, map_smul, map_smul, ←smul_sub]
    exact b.read.smul_mem t (g.rep_ok x)

lemma listen_eq (e a) :
    (listen g s e).val = (S).vertex.mkQ a ↔ b.a a - b.base e ∈ b.read :=
  rep_eq g s e a

/-- The same rigidity and joint uniqueness as in Bridge. -/
lemma listen_injective : Injective (listen g s) := by
  rw [injective_iff_map_eq_zero]
  intro e he
  have hr := (listen_eq g s e 0).mp (by rw [he,map_zero];rfl)
  rw [map_zero, zero_sub, neg_mem_iff] at hr
  have k := g.base_eq e
  have t : b.nom e = 0 :=
    (s.solve _ (s.send _ hr) ⟨_,rfl⟩).unique
      (by rw [k,sub_self]; exact Submodule.zero_mem _)
      ⟨_,hr,by rw [map_zero, sub_zero]⟩
  rw [t,map_zero] at k
  have v := s.rigid _ hr k
  rw [Bridge.base, LinearMap.add_apply, LinearMap.comp_apply, t,map_zero,add_zero] at v
  exact g.joint _ t v

lemma listen_surjective : Surjective (listen g s) := by
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := (S).vertex.mkQ_surjective x
  rw [Shade.mem_kernel] at hx
  change b.b (J.d _) ∈ b.obs at hx
  rw [g.move] at hx
  obtain ⟨t,⟨x,hx,eq⟩,-⟩ := s.solve _ hx ⟨_,rfl⟩
  obtain ⟨e,-,he⟩ := (g.exam_beta t (b.a a - x)).mp (by rw [map_sub,eq,sub_sub_cancel])
  exact ⟨e,Subtype.ext ((listen_eq g s e a).mpr (by rwa [he,sub_sub_cancel]))⟩

lemma presents {m : b.E → J.A → Prop}
    (can : ∀ e, ∃ a, m e a)
    (hit : ∀ e a, m e a → b.a a - b.base e ∈ b.read) :
    (S).Presents g.proj m :=
  ⟨LinearEquiv.ofBijective _ ⟨listen_injective g s, listen_surjective g s⟩,rfl,
    can, fun e a h => (listen_eq g s e a).mpr (hit e a h)⟩

end OnBridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
