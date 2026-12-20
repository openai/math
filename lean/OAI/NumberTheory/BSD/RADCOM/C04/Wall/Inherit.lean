module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.RayPencil

/-!
# Inheriting Koszul pullbacks
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep.Inheritance
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet} {V W Z : WallRep C J} {D : WallDom}
  {A G H : HMat ℕ} {p q : Wall J} {ℓ : C.LocLen} {v : QRow ℕ}
  {T : Tower} {P : HMat ℕ → Prop} {n m k : MarkMap T C} {x y : T.A}
  {a c t : ℝ}
  {f g : HMat ℕ → C.Arr}

open OneRay

def Inter (K : Pencil W D G H) (M : Pencil Z D G H) (g : HMat ℕ → C.Arr) : Prop :=
  ∀ ⦃A⦄, D.Valid A →
    g (A+G) ⊚ K.x A = M.x A ⊚ g A ∧ g (A+H) ⊚ K.y A = M.y A ⊚ g A

/-- Detect the kernel of a Hom if the target's Koszul square is
left-exact (just joint mono is enough). -/
theorem detect {K : Pencil W D G H} {M : Pencil Z D G H}
    (hg : W.Hom D Z g) (i : Inter K M g)
    (hA : D.Valid A) (z : M.PB A) :
    (K.x A).comap (g (A+G)).ker ⊓ (K.y A).comap (g (A+H)).ker = (g A).ker := by
  have := hg.on hA
  have := hg.on (K.left hA)
  have := hg.on (K.right hA)
  have := K.xon hA
  have := K.yon hA
  have := M.xon hA
  have := M.yon hA
  unfold Pencil.PB at z
  rwₒ [← ker_comp, ← ker_comp, (i hA).1, (i hA).2, ker_comp, ker_comp,
    ← comap_inf, z.ker, comap_bot]

theorem detect_mark
    (hg : W.Hom D Z g) (i : m.Intertwine D P k g)
    (pc : D.MarkClosed P) (ml : W.MarkLaws D P m) (mz : Z.MarkLaws D P k)
    (lz : k.Lex D P)
    (hA : D.Valid A) (hH : P H) (hS : H.Step) (pen : T.Pencil H x y) :
    (m H A x).comap (g (A+H)).ker ⊓ (m H A y).comap (g (A+H)).ker = (g A).ker :=
  detect (K := Pencil.mark pc ml hH pen) (M := Pencil.mark pc mz hH pen) hg
    (fun _ a => ⟨i a hH pen.left, i a hH pen.right⟩) hA (lz hA hH hS pen)

/-- Kernel diagram. -/
structure Kernel (V W Z : WallRep C J) (D : WallDom) (f g : HMat ℕ → C.Arr) : Prop where
  incl : V.Hom D W f
  out : W.Hom D Z g
  mono {A : HMat ℕ} : D.Valid A → (f A).Mono
  exact {A : HMat ℕ} : D.Valid A → (f A).im = (g A).ker

namespace Kernel

variable (h : Kernel V W Z D f g)
include h

theorem pb {L : Pencil V D G H} {K : Pencil W D G H} {M : Pencil Z D G H}
    (i : Inter L K f) (j : Inter K M g)
    (hA : D.Valid A) (w : K.PB A) (z : M.PB A) :
    L.PB A := by
  unfold Pencil.PB at w ⊢
  have b := K.left hA
  have c := K.right hA
  have := h.incl.on hA
  have := h.incl.on b
  have := h.incl.on c
  have := L.xon hA
  have := L.yon hA
  have := K.xon hA
  have := K.yon hA
  have := K.top hA
  have := K.bot hA
  have := L.top hA
  have := L.bot hA
  apply IsPullback.of_lift_el (by wt) (by wt) (L.comm hA)
  · apply Mono.of_comp (g := f (A+G) ⊞ f (A+H))
    rwₒ [plus_pair, (i hA).1, (i hA).2, ← pair_comp]
    exact w.mono.comp (h.mono hA) (by wt)
  intro u v hu hv e
  have eq : K.y (A+G) (f (A+G) u) = K.x (A+H) (f (A+H) v) := by
    rw [← comp_apply, ← comp_apply, ← (i b).2, ← (i c).1, comp_apply, comp_apply,
        e, add_right_comm A G H]
  obtain ⟨a,ha,ea,ea'⟩ := w.lift_el (by wt) (by wt) eq
  have mem : a ∈ (f A).im := by
    rw [h.exact hA, ← detect h.out j hA z, ← h.exact b, ← h.exact c]
    exact ⟨mem_comap.mpr ⟨ha, mem_im.mpr ⟨u,by wt,ea.symm⟩⟩,
      mem_comap.mpr ⟨by wt, mem_im.mpr ⟨v,by wt,ea'.symm⟩⟩⟩
  obtain ⟨x,hx,rfl⟩ := mem_im.mp mem
  exact ⟨x, by wt,
    (h.mono b).inj (by wt) (by wt) (by rw [← comp_apply, (i hA).1]; exact ea),
    (h.mono c).inj (by wt) (by wt) (by rw [← comp_apply, (i hA).2]; exact ea')⟩

variable [WallRayTheory] [ℓ.Strict]

theorem cover (dc : D.Closed)
    (vl : V.Laws D) (wl : W.Laws D) (zl : Z.Laws D)
    (vr : V.Regular D ℓ) (wx : W.Lex D) (zx : Z.Lex D) :
    V.Cover D := by
  apply vr.cover dc vl
  intro A p q hA hp hq ha
  exact h.pb (L := Pencil.wall dc vl hp hq) (K := Pencil.wall dc wl hp hq)
    (M := Pencil.wall dc zl hp hq)
    (fun _ a => ⟨h.incl.comm a hp, h.incl.comm a hq⟩)
    (fun _ a => ⟨h.out.comm a hp, h.out.comm a hq⟩)
    hA (wx hA hp hq ha) (zx hA hp hq ha)

theorem markCover (dc : D.Closed) (pc : D.MarkClosed P) (ps : D.MarkSteps P)
    (vl : V.MarkLaws D P n) (wl : W.MarkLaws D P m) (zl : Z.MarkLaws D P k)
    (i : n.Intertwine D P m f) (j : m.Intertwine D P k g)
    (vr : V.Regular D ℓ) (wx : m.Lex D P) (zx : k.Lex D P) :
    V.MarkCover D P n := by
  apply vr.markCover dc pc ps vl
  intro A H x y hA hH hS pen
  exact h.pb (L := Pencil.mark pc vl hH pen) (K := Pencil.mark pc wl hH pen)
    (M := Pencil.mark pc zl hH pen)
    (fun _ a => ⟨i a hH pen.left, i a hH pen.right⟩)
    (fun _ a => ⟨j a hH pen.left, j a hH pen.right⟩)
    hA (wx hA hH hS pen) (zx hA hH hS pen)

end Kernel
end OAI.NumberTheory.BSD.RADCOM.WallRep.Inheritance
