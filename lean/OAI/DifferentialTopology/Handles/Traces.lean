module

public import OAI.DifferentialTopology.Handles.ConstructPushout

/-! A trace is a compact Hausdorff cospan of injections up to homeomorphism fixing the two ends. Traces compose by gluing along the common end. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

structure CompactCospan (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  carrier : CompactHausdorff
  left : X → carrier
  right : Y → carrier
  leftInjection : ContinuousInjection left
  rightInjection : ContinuousInjection right

variable {X Y Z W V : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]

instance : Setoid (CompactCospan X Y) where
  r a b := ∃ e : a.carrier ≃ₜ b.carrier, (∀ x, e (a.left x) = b.left x) ∧ ∀ y, e (a.right y) = b.right y
  iseqv :=
    ⟨fun a => ⟨.refl a.carrier, fun _ => rfl, fun _ => rfl⟩,
     fun ⟨h, s, t⟩ => ⟨h.symm, fun x => by rw [← s, h.symm_apply_apply],
                              fun y => by rw [← t, h.symm_apply_apply]⟩,
     fun ⟨e, a, b⟩ ⟨h, s, t⟩ => ⟨e.trans h,
       fun x => by simp [a, s], fun y => by simp [b, t]⟩⟩

def Trace (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :=
  Quotient (inferInstance : (Setoid (CompactCospan X Y)))

variable {i : X → W} {j : Y → W} {p : X → V} {q : Y → V}

def ContinuousInjection.trace (a : ContinuousInjection i) (b : ContinuousInjection j) : Trace X Y :=
  Quotient.mk _ (CompactCospan.mk (compactHausdorff W) i j a b)

lemma exists_representative (u : Trace X Y) :
    ∃ (S : CompactHausdorff) (l : X → S) (r : Y → S) (a : ContinuousInjection l) (b : ContinuousInjection r), a.trace b = u := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep u
  exact ⟨t.carrier, t.left, t.right, t.leftInjection, t.rightInjection, rfl⟩

lemma trace_iff {a : ContinuousInjection i} {b : ContinuousInjection j}
    {c : ContinuousInjection p} {d : ContinuousInjection q} :
    a.trace b = c.trace d ↔ ∃ e : W ≃ₜ V, (∀ x, e (i x) = p x) ∧ ∀ y, e (j y) = q y :=
  ⟨Quotient.exact, by intro e; apply Quotient.sound; exact e⟩

lemma trace_into (a : ContinuousInjection i) (b : ContinuousInjection j) (e : W ≃ₜ V) :
    a.trace b = (a.join (.of_homeomorph e)).trace (b.join (.of_homeomorph e)) :=
  trace_iff.mpr ⟨e, fun _ => rfl, fun _ => rfl⟩

lemma trace_congr {p : X → W} {q : Y → W}
    {a : ContinuousInjection i} {b : ContinuousInjection j} {c : ContinuousInjection p} {d : ContinuousInjection q}
    (u : ∀ x, i x = p x) (v : ∀ y, j y = q y) : a.trace b = c.trace d :=
  trace_iff.mpr ⟨.refl _, u, v⟩

def Trace.reverse : Trace X Y → Trace Y X :=
  Quotient.lift (fun a : CompactCospan X Y => a.rightInjection.trace a.leftInjection)
    (fun _ _ ⟨e, p, q⟩ => trace_iff.mpr ⟨e, q, p⟩)

lemma reverse_trace (a : ContinuousInjection i) (b : ContinuousInjection j) :
    (a.trace b).reverse = b.trace a := rfl

@[simp] lemma Trace.reverse_reverse (u : Trace X Y) : u.reverse.reverse = u := by
  obtain ⟨_, _, _, _, _, rfl⟩ := exists_representative u
  rfl

variable [CompactSpace Y]
namespace Trace
theorem exists_composite (s : Trace X Y) (t : Trace Y Z) :
    ∃ u : Trace X Z,
      ∀ {W V R : CompactHausdorff} {l : X → W} {j : Y → W} {k : Y → V} {r : Z → V}
        {i : W → R} {h : V → R} {a : ContinuousInjection l} {b : ContinuousInjection j} {c : ContinuousInjection k} {d : ContinuousInjection r}
        (p : CompactPushout j k i h),
        a.trace b = s → c.trace d = t → (a.join p.leftInjection).trace (d.join p.rightInjection) = u := by
  obtain ⟨M, j, k, x, y, e⟩ := exists_representative s
  obtain ⟨N, l, r, z, w, f⟩ := exists_representative t
  obtain ⟨R, h1, h2, p⟩ := exists_compactPushout y z
  refine ⟨(x.join p.leftInjection).trace (w.join p.rightInjection), ?_⟩
  intro A B C ia ja ib jb h g a b c d v et ft
  obtain ⟨α, u0, u1⟩ := trace_iff.mp (et.trans e.symm)
  obtain ⟨β, v0, v1⟩ := trace_iff.mp (ft.trans f.symm)
  have pr : CompactPushout ja ib (h1 ∘ α) (h2 ∘ β) := p.iso α β (.refl Y) u1 v0
  obtain ⟨e, u, v⟩ := v.compare pr
  exact trace_iff.mpr ⟨e, by simp [u, u0], by simp [v, v1]⟩

def compose (s : Trace X Y) (t : Trace Y Z) := (exists_composite s t).choose

end Trace

scoped infixr:72 " •• " => Trace.compose

variable {k : Y → V} {l : Z → V} {a : ContinuousInjection i} {b : ContinuousInjection j} {c : ContinuousInjection k} {d : ContinuousInjection l}

lemma compose_via_pushout {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {g : W → A} {h : V → A} (e : CompactPushout j k g h)
    (a : ContinuousInjection i) (b : ContinuousInjection j) (c : ContinuousInjection k) (d : ContinuousInjection l) :
    a.trace b •• c.trace d = (a.join e.leftInjection).trace (d.join e.rightInjection) :=
  ((Trace.exists_composite (a.trace b) (c.trace d)).choose_spec
    (W := compactHausdorff W) (V := compactHausdorff V) (R := compactHausdorff A) e rfl rfl).symm

@[simp] lemma reverse_mul (s : Trace X Y) (t : Trace Y Z) : (s •• t).reverse = t.reverse •• s.reverse := by
  obtain ⟨_, _, _, a, b, rfl⟩ := exists_representative s
  obtain ⟨_, _, _, c, d, rfl⟩ := exists_representative t
  obtain ⟨_, _, _, u⟩ := exists_compactPushout b c
  rw [compose_via_pushout u, reverse_trace, reverse_trace, reverse_trace, compose_via_pushout u.swap]

lemma trace_assoc {Q : Type} [TopologicalSpace Q] [CompactSpace Z]
    (s : Trace X Y) (t : Trace Y Z) (u : Trace Z Q) :
    (s •• t) •• u = s •• (t •• u) := by
  obtain ⟨A, _, _, a, b, rfl⟩ := exists_representative s
  obtain ⟨B, _, r, c, d, rfl⟩ := exists_representative t
  obtain ⟨C, _, v, e, f, rfl⟩ := exists_representative u
  obtain ⟨D, _, j, h⟩ := exists_compactPushout b c
  obtain ⟨E, _, m, g⟩ := exists_compactPushout (d.join h.rightInjection) e
  obtain ⟨F, _, n, k⟩ := exists_compactPushout d e
  obtain ⟨q, p,-, w⟩ := h.assoc g k
  rw [compose_via_pushout h, compose_via_pushout g, compose_via_pushout k, compose_via_pushout p]
  apply trace_congr fun _ => rfl
  exact fun x => (w (v x)).symm

end DifferentialTopology.Handles

end

end

end OAI
