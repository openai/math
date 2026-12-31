module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Orchard
public import OAI.NumberTheory.Langlands.BlochKato.Square.Generate
public import OAI.NumberTheory.Langlands.BlochKato.Section.Extension

/-!
# Corner mirrors

A mirror relation extends a base crown to a refined corner crown when possible.
No assumption that every leaf extends. We select natural crowns which extend to
natural ones in each mirror, giving a grove. Generation commutes provided we
use visible shifts (which need not exhaust the corner shifts).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

variable {C C' : Canopy} {D : DivSys}

structure Mirror (O : Orchard C D) (R : Reader C') where
  rel : C.Crown → C'.Crown → Prop
  sup {ι : Type} {x : ι → C.Crown} {y : ι → C'.Crown} (h : ∀ i, rel (x i) (y i)) :
    rel (⨆ i, x i) (⨆ i, y i)
  inf {ι : Type} {x : ι → C.Crown} {y : ι → C'.Crown} (h : ∀ i, rel (x i) (y i)) :
    rel (⨅ i, x i) (⨅ i, y i)
  mask_rel (u) {x y} : rel x y → rel (mask u x) (mask u y)
  gap_rel {x y x' y'} (h : rel x y) (k : rel x' y') (w) :
    gap (y w) (y' w) = gap (x w) (x' w)
  push : C.P → C'.P
  shift (p x y) : rel (C.shift p x) (C'.shift (push p) y) ↔ rel x y
  visible : Palette C' D
  ink {p} (hp : 0 ≤ p) : visible.ink p = push (O.A.ink p)
  rich : visible.Rich R
  scalar (d) : ∃ y, rel (O.scalar d) y ∧ R.Natural y

namespace Mirror

variable {O : Orchard C D} {R : Reader C'} (M : Mirror O R)

theorem mono {x y x' y'} (h : M.rel x y) (k : M.rel x' y') (l : x ≤ x') :
    y ≤ y' := by
  intro w
  rw [← gap_eq_zero, M.gap_rel h k, gap_eq_zero]
  exact l w

theorem unique {x y z} (h : M.rel x y) (k : M.rel x z) : y = z :=
  le_antisymm (M.mono h k le_rfl) (M.mono k h le_rfl)

theorem top : M.rel ⊤ ⊤ := by
  simpa using M.inf (x := fun _ : Empty => ⊤) (y := fun _ => ⊤) (fun i => i.elim)

theorem gen (u) {x y} (h : M.rel x y) :
    M.rel (O.A.gen u x) (M.visible.gen u y) := by
  rw [Palette.gen, Palette.gen, iSup_subtype', iSup_subtype']
  refine M.sup fun p => ?_
  rw [M.ink p.property, M.shift]
  exact M.mask_rel _ h

/-- Extends to a natural crown. -/
def Extends (x) := ∃ y, M.rel x y ∧ R.Natural y

theorem extends_sup {ι : Type} {x : ι → C.Crown} (h : ∀ i, M.Extends (x i)) :
    M.Extends (⨆ i, x i) := by
  choose y hy ky using h
  exact ⟨_, M.sup hy, Reader.natural_iSup ky⟩

theorem extends_inf {ι : Type} {x : ι → C.Crown} (h : ∀ i, M.Extends (x i)) :
    M.Extends (⨅ i, x i) := by
  choose y hy ky using h
  exact ⟨_, M.inf hy, Reader.natural_iInf ky⟩

@[simp] theorem extends_shift (p x) : M.Extends (C.shift p x) ↔ M.Extends x := by
  constructor
  · rintro ⟨y,h,k⟩
    have t := (M.shift p _ _).mpr M.top
    obtain ⟨z,rfl⟩ := C'.range _ (M.mono h t (C.mono _ le_top))
    exact ⟨_, (M.shift ..).mp h, (Reader.natural_shift _).mp k⟩
  · rintro ⟨y,h,k⟩
    exact ⟨_, (M.shift ..).mpr h, (Reader.natural_shift _).mpr k⟩

theorem extends_gen {u} (hu : Room u) {x} (hx : M.Extends x) :
    M.Extends (O.A.gen u x) := by
  obtain ⟨y,h,k⟩ := hx
  exact ⟨_, M.gen _ h, M.visible.natural_gen M.rich hu k⟩

end Mirror

namespace Orchard

variable (O : Orchard C D)
variable {ι : Type} {c : ι → Canopy} {r : ∀ i, Reader (c i)}
    (m : ∀ i, Mirror O (r i))

/-- Grove of natural crowns remaining natural in each corner. -/
def mirrored : Grove O where
  sub := CompleteSublattice.mk' {x | O.R.Natural x ∧ ∀ i, (m i).Extends x}
    (by
      intro s h
      rw [sSup_eq_iSup']
      exact ⟨Reader.natural_iSup (fun x => (h x.property).1),
        fun i => (m i).extends_sup (fun x => (h x.property).2 i)⟩)
    (by
      intro s h
      rw [sInf_eq_iInf']
      exact ⟨Reader.natural_iInf (fun x => (h x.property).1),
        fun i => (m i).extends_inf (fun x => (h x.property).2 i)⟩)
  nat h := h.1
  shift p x := and_congr (Reader.natural_shift p)
    (forall_congr' fun i => (m i).extends_shift p x)
  scalar d := ⟨O.natural d, fun i => (m i).scalar d⟩
  gen {_} hu {_} hx := ⟨O.A.natural_gen O.rich hu hx.1,
    fun i => (m i).extends_gen hu (hx.2 i)⟩

theorem mem_mirrored (x) : x ∈ (O.mirrored m).sub ↔
    O.R.Natural x ∧ ∀ i, (m i).Extends x := Iff.rfl

/-- Grove of all natural crowns. -/
def allNatural : Grove O :=
  O.mirrored (c := fun _ => C) (r := fun _ => O.R) (fun i : Empty => i.elim)

theorem mem_allNatural (x) : x ∈ O.allNatural.sub ↔ O.R.Natural x := by
  simp [allNatural, mem_mirrored]

end Orchard

/-- Lift a base-to-corner extension along harvests. -/
theorem Mirror.extension {E : DivSys} {O : Orchard C D} {T : Orchard C' E}
    (M : Mirror O T.R) {G : Grove O} {I : IntFam D} {J : IntFam E}
    (H : Harvest G I) (K : Harvest T.allNatural J)
    (h : ∀ x ∈ G.sub, M.Extends x)
    (j : D.pr →+ E.pr)
    (hj : ∀ p, 0 ≤ p → T.A.ink (j p) = M.push (O.A.ink p)) :
    ∃ e : IntExtension j I J, ∀ x, M.rel (H.emb x) (K.emb (e.hom x)) := by
  have ex (x : I) : ∃ y, M.rel (H.emb x) (K.emb y) := by
    obtain ⟨z,hz,k⟩ := h _ (H.mem x)
    obtain ⟨y,rfl⟩ := (K.range _).mp ((T.mem_allNatural _).mpr k)
    exact ⟨_,hz⟩
  choose f hf using ex
  let g : CompleteLatticeHom I J := {
    toFun := f
    map_sSup' s := by
      apply K.inj
      refine M.unique (hf _) ?_
      rw [sSup_image, iSup_subtype', sSup_eq_iSup', map_iSup, map_iSup]
      exact M.sup (fun _ => hf _)
    map_sInf' s := by
      apply K.inj
      refine M.unique (hf _) ?_
      rw [sInf_image, iInf_subtype', sInf_eq_iInf', map_iInf, map_iInf]
      exact M.inf (fun _ => hf _)
  }
  refine ⟨⟨g, ?_, ?_⟩, hf⟩
  · intro p hp x
    apply K.inj
    refine M.unique (hf _) ?_
    rw [H.cut, K.cut, hj p hp, M.shift]
    exact hf x
  · intro w x y
    rw [H.ell,K.ell]
    exact congrArg ENNReal.ofReal (M.gap_rel (hf x) (hf y) w)

end OAI.NumberTheory.Langlands.BlochKato.Square
