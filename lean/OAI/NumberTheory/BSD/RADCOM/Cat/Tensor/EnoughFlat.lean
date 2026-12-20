module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Flat quotient lemma

A short exact sequence ending in a flat object stays short exact on
tensoring with any object admitting a flat cover. As a consequence,
using enough flat objects:

* flats are extension closed and closed under kernels of epis;
* in the abelian case a quotient of a flat object in a short exact sequence is flat
  iff that sequence stays short exact on tensoring.

Otherwise only regularity and right exactness required.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Reg] [C.RightExact]
  {X Y Z : C.Ob} {U V : C.Cut} {f g p : C.Arr}

section
variable [C.Rectangle]

theorem Arr.Epi.mono_mul_tgt_iff (e : p.Epi)
    (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono ↔
      f.im * p.src.full ⊓ f.tgt.full * p.ker = f.im * p.ker := by
  rwₒ [Mono,
       ← (e.id_mul f.src).comap_inj,
       ← ker_comp, cylinder_comm, ker_comp, comap_bot,
       e.ker_id_mul, e.ker_id_mul,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_mul_id_full]

theorem Arr.Epi.mono_tgt_mul_iff (e : p.Epi)
    (m : (p.src.id * f).Mono) :
    (p.tgt.id * f).Mono ↔
      p.ker * f.tgt.full ⊓ p.src.full * f.im = p.ker * f.im := by
  rwₒ [Mono,
       ← (e.mul_id f.src).comap_inj,
       ← ker_comp, ← cylinder_comm, ker_comp, comap_bot,
       e.ker_mul_id, e.ker_mul_id,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_id_mul_full, inf_comm]


/-- The two cylinders intersect correctly when one quotient is flat. -/
theorem Arr.Epi.exchange_ker (e : g.Epi) (s : g.tgt.Flat) (hv : V ≤ Y.full) :
    g.ker * Y.full ⊓ g.src.full * V = g.ker * V := by
  obtain ⟨i,m,t,rfl⟩ : ∃ i : C.Arr, i.Mono ∧ i.tgt = Y ∧ i.im = V :=
    ⟨_, mono_incl Y V, tgt_incl .., im_incl hv⟩
  have h : g.src.full * i.im = (g.src.id * i).im := by rw [im_mul, im_id]
  rwₒ [← t, ← e.ker_mul_id, h, inf_comm, ← Arr.map_comap, ← ker_comp,
       cylinder_comm, (s.mono_id_mul m).ker_comp, e.ker_mul_id,
       map_id_mul_full]

/-- Relative preimage needed to descend injectivity from a cover. -/
theorem ShortExact.comap_tensor_cylinder (h : ShortExact f g) (s : g.tgt.Flat)
    (hv : V ≤ Y.full) (m : (f * Y.id).Mono) :
    (f * Y.id).comap (f.tgt.full * V) = f.src.full * V := by
  apply (m.map_inj (by wt) (by wt)).mp
  rwₒ [map_comap, im_mul, im_id, map_mul_id_full, h.eq, h.mid,
       h.epi.exchange_ker s hv]

end

theorem ShortExact.mono_tensor_descend (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono := by
  let := regRectangle C
  rw [e.mono_mul_tgt_iff m, h.eq, h.mid]
  exact h.epi.exchange_ker s (by wt)

theorem ShortExact.mul_id_of_cover (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (r : p.src.Flat) :
    ShortExact (f * p.tgt.id) (g * p.tgt.id) :=
  ⟨h.toExact.mul_id_of_epi h.epi _,
   h.mono_tensor_descend s e (r.mono_mul_id h.mono), h.epi.mul_id _⟩

theorem ShortExact.mul_id_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (f * Y.id) (g * Y.id) := by
  obtain ⟨p,rfl,e,r⟩ := EnoughFlat.cover Y
  exact h.mul_id_of_cover s e r

theorem ShortExact.id_mul_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (Y.id * f) (Y.id * g) :=
  ⟨h.toExact.id_mul_of_epi h.epi Y, (h.mul_id_of_flat_tgt s Y).mono.mul_flip,
   h.epi.id_mul _⟩

theorem Ob.Flat.of_tensor_mono (r : f.tgt.Flat)
    (m : ∀ Y : C.Ob, (f * Y.id).Mono) :
    f.src.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  have h := (r.mono_id_mul mi).comp (m i.src) (by wt)
  rw [← cylinder_comm] at h
  exact h.of_comp

theorem ShortExact.flat_left [C.EnoughFlat]
    (h : ShortExact f g) (r : f.tgt.Flat) (s : g.tgt.Flat) :
    f.src.Flat :=
  r.of_tensor_mono fun Y => (h.mul_id_of_flat_tgt s Y).mono

omit [C.Tensor] [C.Reg] [C.RightExact] in
/-- Tiny four lemma: check injectivity on the left and on projecting to the right. -/
theorem Exact.mono_of_pair (h : Exact f g)
    {v w k : C.Arr} (t : f.tgt = v.src)
    (m : (v ⊚ f).Mono) (e : k ⊚ v = w ⊚ g)
    (u : g.tgt = w.src) (n : w.Mono) :
    v.Mono := by
  have a : v.ker ≤ f.im := by
    rw [h.eq, ← n.ker_comp u, ← e]
    exact ker_le_ker_comp ..
  rw [Mono, ← inf_of_le_right a, ← map_comap, ← ker_comp t, m.ker, map_bot]

theorem ShortExact.flat_middle [C.EnoughFlat]
    (h : ShortExact f g) (r : f.src.Flat) (s : g.tgt.Flat) :
    f.tgt.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  have m := (h.mul_id_of_flat_tgt s i.tgt).mono.comp (r.mono_id_mul mi) (by wt)
  rw [cylinder_comm] at m
  apply (h.toExact.mul_id_of_epi h.epi i.src).mono_of_pair (by wt) m
    (k := g * i.tgt.id) _ (by wt) (s.mono_id_mul mi)
  rw [h.mid, cylinder_comm]

section
-- Flat cokernel criterion in the abelian case.

variable [C.Coker]

theorem ShortExact.flat_right_of_forall_mono (h : ShortExact f g) (r : g.src.Flat)
    (m : ∀ Y : C.Ob, (f * Y.id).Mono) :
    g.tgt.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  let := regRectangle C
  rw [h.epi.mono_tgt_mul_iff (r.mono_id_mul mi)]
  have a := ((epi_proj i.tgt i.im).mono_mul_tgt_iff (m _)).mp (m _)
  rwa [ker_proj (by wt), src_proj, h.eq, h.mid] at a

theorem ShortExact.flat_right_iff [C.EnoughFlat] (h : ShortExact f g) (r : g.src.Flat) :
    g.tgt.Flat ↔ ∀ Y : C.Ob, (f * Y.id).Mono :=
  ⟨fun s Y => (h.mul_id_of_flat_tgt s Y).mono,
   h.flat_right_of_forall_mono r⟩

end

end OAI.NumberTheory.BSD.RADCOM.Sheet
