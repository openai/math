module
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.C04.Panel.Stable
public import OAI.NumberTheory.BSD.C07.Pair.Pull

/-!
# Coupling stability API
-/

public section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.C07.Coupling

variable {L : Type*} [RankLat L] {G : Type*} {p q : Coupling L G} {x y : L}

lemma stable_top (p : Coupling L G) : p.Stable ⊤ :=
  ⟨p.v.stable_top, p.h.stable_top⟩

lemma stable_bot (p : Coupling L G) : p.Stable ⊥ :=
  ⟨p.v.stable_bot, p.h.stable_bot⟩

lemma Stable.inf (hx : p.Stable x) (hy : p.Stable y) : p.Stable (x ⊓ y) :=
  ⟨hx.1.inf hy.1, hx.2.inf hy.2⟩

lemma Stable.sup (hx : p.Stable x) (hy : p.Stable y) : p.Stable (x ⊔ y) :=
  ⟨hx.1.sup hy.1, hx.2.sup hy.2⟩

lemma Stable.iSup {ι : Sort*} {x : ι → L} (hx : ∀ i, p.Stable (x i)) :
    p.Stable (⨆ i, x i) :=
  ⟨Panel.Stable.iSup (fun i => (hx i).1), Panel.Stable.iSup (fun i => (hx i).2)⟩

lemma Stable.iInf {ι : Sort*} {x : ι → L} (hx : ∀ i, p.Stable (x i)) :
    p.Stable (⨅ i, x i) :=
  ⟨Panel.Stable.iInf (fun i => (hx i).1), Panel.Stable.iInf (fun i => (hx i).2)⟩

lemma Comm.stable_v (h : p.Comm q) (g : G) (t : ℝ) :
    p.Stable (q.v.pkt g t) :=
  ⟨h.1 g t, h.2.2.1 g t⟩

lemma Comm.stable_h (h : p.Comm q) (g : G) (t : ℝ) :
    p.Stable (q.h.pkt g t) :=
  ⟨h.2.1 g t, h.2.2.2 g t⟩

lemma Comm.stable_rect (h : p.Comm q) (g : G) (b c : ℝ) :
    p.Stable (q.rect g b c) :=
  (h.stable_v g b).inf (h.stable_h g c)

variable [Infinite G]

lemma Comm.symm (h : p.Comm q) : q.Comm p :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

lemma _root_.OAI.NumberTheory.BSD.C07.pulls_pkt (P : Panel L G) (g : G) (t : ℝ) :
    PullsOn (P.pkt g t) P.Stable := by
  apply PullsOn.of_iSup
  intro A hA
  exact Panel.Stable.pkt_inf_iSup hA g t

lemma pulls_rect (p : Coupling L G) (hvh : p.v.Comm p.h) (g : G) (b c : ℝ) :
    PullsOn (p.rect g b c) p.Stable :=
  (pulls_pkt p.v g b).inf (pulls_pkt p.h g c)
    (fun _ hx => hx.2)
    (fun _ hx => (hvh g c).inf hx.1)

lemma rect_inf_iSup (p : Coupling L G) (hvh : p.v.Comm p.h)
    {ι : Sort*} {x : ι → L} (hx : ∀ i, p.Stable (x i)) (g : G) (b c : ℝ) :
    p.rect g b c ⊓ (⨆ i, x i) = ⨆ i, p.rect g b c ⊓ x i :=
  (p.pulls_rect hvh g b c).inf_iSup hx

lemma rect_inf_sup (p : Coupling L G) (hvh : p.v.Comm p.h)
    (hx : p.Stable x) (hy : p.Stable y) (g : G) (b c : ℝ) :
    p.rect g b c ⊓ (x ⊔ y) = (p.rect g b c ⊓ x) ⊔ (p.rect g b c ⊓ y) :=
  (p.pulls_rect hvh g b c).inf_sup hx hy

lemma Stable.len_inf_rect (hx : p.Stable x) (hvh : p.v.Comm p.h)
    (g : G) (b c : ℝ) :
    len (x ⊓ p.rect g b c) =
      len x * min 1 (max b 0 / p.v.width) * min 1 (max c 0 / p.h.width) := by
  rw [rect, ← inf_assoc,
    (hx.2.inf (hvh.symm g b)).len_inf_pkt,
    hx.1.len_inf_pkt]

lemma Stable.len_inf_rect_of_mem (hx : p.Stable x) (hvh : p.v.Comm p.h)
    (g : G) {b c : ℝ} (hb : b ∈ Set.Icc 0 p.v.width)
    (hc : c ∈ Set.Icc 0 p.h.width) :
    len (x ⊓ p.rect g b c) =
      len x * (b / p.v.width) * (c / p.h.width) := by
  rw [hx.len_inf_rect hvh,
    max_eq_left hb.1, min_eq_right ((div_le_one p.v.pos).mpr hb.2),
    max_eq_left hc.1, min_eq_right ((div_le_one p.h.pos).mpr hc.2)]

lemma len_rect_of_mem (p : Coupling L G) (hvh : p.v.Comm p.h)
    (g : G) {b c : ℝ} (hb : b ∈ Set.Icc 0 p.v.width)
    (hc : c ∈ Set.Icc 0 p.h.width) :
    len (p.rect g b c) =
      total L * (b / p.v.width) * (c / p.h.width) := by
  simpa using p.stable_top.len_inf_rect_of_mem hvh g hb hc

end OAI.NumberTheory.BSD.C07.Coupling
