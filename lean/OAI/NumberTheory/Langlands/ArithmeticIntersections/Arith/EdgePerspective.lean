module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatEdge

/-!
# Perspectivity of edge copies

If two lattice edges represent the same quotient, the two axis tops
in their direct sum are perspective via the diagonal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem Bundle.shadow_bip (A B : R.Bundle) {L : Form A.gen} {M : Form B.gen}
    (h : L ≤ A.form) (k : M ≤ B.form) :
    (A.bip B).shadow (L.bip M) = (A.shadow L).prod (B.shadow M) := by
  have he := ((A.bip B).shadow_reframe (L.rep.bip M.rep) (.refl _)
    (bip.map (A.fromForm h) (B.fromForm k))
    (by rw [map_bip_map, map_fromForm, map_fromForm]; simp; rfl)).2
  rwa [Form.reframe_refl, bip.range_map, range_fromForm, range_fromForm] at he

namespace Place.Lat

private theorem perspective_sb {X Y Z : R.C} {p : Mor X Z} {q : Mor Y Z}
    (hp : p.Epic) (hq : q.Epic) :
    ∃ d : Sb (Langlands.bip X Y), p.ker.prod q.ker ≤ d ∧
      p.ker.prod ⊤ ⊓ d = (⊤ : Sb X).prod q.ker ⊓ d ∧
      p.ker.prod ⊤ ⊔ d = (⊤ : Sb X).prod q.ker ⊔ d := by
  let f : Mor (Langlands.bip X Y) Z := (bip.fst ≫ₐ p) - (bip.snd ≫ₐ q)
  have hm a : a ∈ f.ker ↔ p (bip.fst.act a) = q (bip.snd.act a) := by
    simp [f, sub_eq_zero]
  have hp' : f.push (p.ker.prod ⊤) = ⊤ := by
    refine top_unique ?_
    intro z _
    obtain ⟨y, hy⟩ := hq (-z)
    exact ⟨bip.pair 0 y, by simp, by simp [f, hy]⟩
  have hq' : f.push ((⊤ : Sb X).prod q.ker) = ⊤ := by
    refine top_unique ?_
    intro z _
    obtain ⟨x, rfl⟩ := hp z
    exact ⟨bip.pair x 0, by simp, by simp [f]⟩
  refine ⟨f.ker, ?_, ?_, ?_⟩
  · intro a ha
    rw [hm]
    rw [Sb.mem_prod, Mor.mem_ker, Mor.mem_ker] at ha
    rw [ha.1, ha.2]
  · refine Sb.ext fun a => ?_
    simp only [Sb.mem_inf, hm, Sb.mem_prod, Sb.mem_top, Mor.mem_ker, and_true, true_and]
    exact ⟨fun ⟨h, k⟩ => ⟨k.symm.trans h, k⟩, fun ⟨h, k⟩ => ⟨k.trans h, k⟩⟩
  · rw [← Mor.pull_push, ← Mor.pull_push, hp', hq']

variable {v : R.Place} {A B : R.Bundle}

/-- Opposite corners in the sum of edges are perspective. -/
theorem Edge.corner {x y : v.Lat A} {a b : v.Lat B} {X : R.C}
    (h : x.Edge y X) (k : a.Edge b X) :
    ∃ d, x.bip b ⊓ d = y.bip a ⊓ d ∧ x.bip b ⊔ d = y.bip a ⊔ d := by
  let C := y.form.rep
  let D := b.form.rep
  let U := C.bip D
  have hy : C.form = y.form := Form.form_rep _
  have hb : D.form = b.form := Form.form_rep _
  have hx : x.form ≤ C.form := h.form.le.trans hy.ge
  have ha : a.form ≤ D.form := k.form.le.trans hb.ge
  obtain ⟨p, hp⟩ := h.form
  obtain ⟨q, hq⟩ := k.form
  have hxa : U.shadow (x.bip a).form = p.ker.prod q.ker := by
    rw [hp.ker, hq.ker]
    exact C.shadow_bip D hx ha
  have hxb : U.shadow (x.bip b).form = p.ker.prod ⊤ := by
    rw [hp.ker, form_bip, ← hb, ← D.shadow_self]
    exact C.shadow_bip D hx le_rfl
  have hya : U.shadow (y.bip a).form = (⊤ : Sb C.obj).prod q.ker := by
    rw [hq.ker, form_bip, ← hy, ← C.shadow_self]
    exact C.shadow_bip D le_rfl ha
  obtain ⟨d, hd, hi, hs⟩ := perspective_sb hp.epic hq.epic
  rw [← hxa] at hd
  rw [← hxb, ← hya] at hi hs
  have hl : x.bip a ≤ y.bip b := Form.bip_mono h.form.le k.form.le
  obtain ⟨L, hL, rfl⟩ := U.exists_shadow d (top_unique
    ((U.fiber_shadow hl).ge.trans (U.monotone_fiber hd)))
  rw [U.shadow_le_shadow hl hL] at hd
  obtain ⟨s, hs'⟩ := (x.bip a).exists_scalar_le
  obtain ⟨t, ht'⟩ := (y.bip b).exists_le_scalar
  let z : v.Lat (A.bip B) :=
    ⟨L, s, t, le_trans hs' hd, hL.trans ht'⟩
  have hz : z ≤ y.bip b := hL
  have h1 : x.bip b ≤ y.bip b := Form.bip_mono h.form.le le_rfl
  have h2 : y.bip a ≤ y.bip b := Form.bip_mono le_rfl k.form.le
  have eq {u w : v.Lat (A.bip B)} (hu : u ≤ y.bip b) (hw : w ≤ y.bip b)
      (he : U.shadow u.form = U.shadow w.form) : u = w :=
    le_antisymm ((U.shadow_le_shadow hu hw).mp he.le)
      ((U.shadow_le_shadow hw hu).mp he.ge)
  refine ⟨z, eq (inf_le_left.trans h1) (inf_le_left.trans h2) ?_,
    eq (sup_le h1 hz) (sup_le h2 hz) ?_⟩
  · rw [U.shadow_glb h1 hz (isGLB_form ..), U.shadow_glb h2 hz (isGLB_form ..)]
    exact hi
  · rw [U.shadow_lub h1 hz (isLUB_form ..), U.shadow_lub h2 hz (isLUB_form ..)]
    exact hs

end Place.Lat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
