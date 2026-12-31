module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! # Carrier escort under diagonal transport

To decode retention statements in the strong-extension case: data
transported along a passage can use arbitrary bridges at their
carriers. The diagonal comparison is coherent and intertwines
window transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

open scoped Ac
variable {I : Type} {U : UFrame I} {S T : Arith}
  {p : Passage U (fun _ => S) T} {m : Map S T} (d : Diagonal p m)
  {A B : S.Bundle} {X Y : T.Bundle}
  (a : Bridge p (fun _ => A) X) (b : Bridge p (fun _ => B) Y)

abbrev escort : IsoA (m.c A.obj) X.obj := (d.bridge A).comp a

theorem escort_cut {x : A.Cut} {y : X.Cut} (h : a.Cut (fun _ => x) y) :
    ((m.bundle A).map X (d.escort a).hom).push (m.g.sub x) = y := by
  have w := (d.cut A x).via (D := X) ((d.bridge A).comp a)
  rw [Bridge.via_comp] at w
  exact w.unique h

theorem escort_mor (f : Mor A.obj B.obj) :
    m.c.Carries (d.escort a) (d.escort b) f (a.mor b (fun _ => f)) := by
  unfold AF.Carries escort
  rw [Bridge.comp_hom, Bridge.comp_hom, ← d.mor, ← Bridge.mor_seq, ← Bridge.mor_seq]
  simp

theorem escort_unit : d.escort p.unit = m.tc.unit.symm := by
  unfold escort
  rw [Bridge.via_symm d.unit, Bridge.comp_via]

theorem escort_tensor :
    d.escort (a.tensor b) =
      (m.tc.mul A.obj B.obj).symm.trans ((d.escort a).tensor (d.escort b)) := by
  let e := (m.tc.mul A.obj B.obj).symm
  let f := (d.escort a).tensor (d.escort b)
  have w := Bridge.via_symm (d.tensor A B)
  have g : (d.bridge (A.tensor B)).via (B' := X.tensor Y) (e.trans f) = a.tensor b := by
    rw [← Bridge.via_via (Y := (m.bundle A).tensor (m.bundle B)),
      ← w, Bridge.via_tensor (Z := X) (W := Y)]
    unfold escort
    rw [Bridge.via_comp, Bridge.via_comp]
  change _ = e.trans f
  unfold escort
  rw [← g, Bridge.comp_via]

variable {v : S.Place} {w : T.Place} (hv : m.place v = w) (br : PlaceBridge p (fun _ => v) w)
    (s t : ℝ)

abbrev window : IsoA (m.c (v.reduce s t A.obj)) (w.reduce s t X.obj) :=
  (m.reduceIso hv s t A.obj).trans ((w.reduce s t).iso (d.escort a))

variable [GoodModelAPI]

theorem window_reduce (f : Mor A.obj B.obj) :
    m.c.Carries (d.window a hv s t) (d.window b hv s t)
      ((v.reduce s t).map f)
      (br.mor a b (fun _ => (v.reduce s t).map f)) := by
  rw [br.mor_reduce a b (fun _ => f)]
  unfold AF.Carries
  simp only [window, IsoA.trans_hom, AF.iso_hom]
  have hr : m.c.map ((v.reduce s t).map f) ≫ₐ (m.reduceIso hv s t B.obj).hom =
      (m.reduceIso hv s t A.obj).hom ≫ₐ (w.reduce s t).map (m.c.map f) :=
    m.reduceHom_nat hv s t f
  have he : m.c.map f ≫ₐ (d.escort b).hom =
      (d.escort a).hom ≫ₐ a.mor b (fun _ => f) :=
    d.escort_mor a b f
  rw [← Mor.seq_assoc, hr, Mor.seq_assoc,
    Mor.seq_assoc, ← AF.map_seq, ← AF.map_seq, he]

theorem escort_win (P : Sb (v.reduce s t A.obj)) :
    m.c.subVia (d.window a hv s t) P = br.win a s t (fun _ => P) := by
  obtain ⟨C, f, rfl⟩ := v.exists_range_reduce A s t P
  rw [br.win_range (d.bridge C)]
  exact (d.window_reduce (d.bridge C) a hv br s t f).subVia_range m.exactC

omit [GoodModelAPI] in
/-- Any window arrow has a row-graph presentation. -/
private theorem roof (f : Mor (v.reduce s t A.obj) (v.reduce s t B.obj)) :
    ∃ (C : S.Bundle) (g : Mor C.obj A.obj) (h : Mor C.obj B.obj),
      ((v.reduce s t).map g).Epic ∧
      (v.reduce s t).map g ≫ₐ f = (v.reduce s t).map h := by
  let F := v.reduce s t
  let i : Mor (F A.obj) (F (bip A.obj B.obj)) :=
    bip.lift (aid _) f ≫ₐ (F.bipIso _ _).inv
  have h₁ : i ≫ₐ F.map bip.fst = aid _ := by simp [i]
  have h₂ : i ≫ₐ F.map bip.snd = f := by simp [i]
  obtain ⟨C, k, hk⟩ := v.exists_range_reduce (A.bip B) s t i.range
  refine ⟨C, k ≫ₐ bip.fst, k ≫ₐ bip.snd, ?_, ?_⟩
  · rw [AF.map_seq, Mor.epic_iff_range, Mor.range_seq, hk, ← Mor.range_seq, h₁,
      Mor.range_aid]
  · have hi : i.Monic := Mor.Monic.of_seq (by rw [h₁]; exact (IsoA.refl _).hom_monic)
    obtain ⟨l, hl⟩ := hi.exists_lift _ hk.le
    rw [AF.map_seq, AF.map_seq, ← hl, Mor.seq_assoc l i, h₁, Mor.seq_assoc l i,
      h₂, Mor.seq_aid]

theorem escort_window_mor (f : Mor (v.reduce s t A.obj) (v.reduce s t B.obj)) :
    m.c.Carries (d.window a hv s t) (d.window b hv s t) f
      (br.mor a b (fun _ => f)) := by
  obtain ⟨C, g, h, hg, e⟩ := roof s t f
  unfold AF.Carries
  apply (m.exactC.map_epic hg).cancel.mp
  have hg' := d.window_reduce (d.bridge C) a hv br s t g
  have hh := d.window_reduce (d.bridge C) b hv br s t h
  unfold AF.Carries at hg' hh
  rw [← Mor.seq_assoc, ← AF.map_seq, e, hh, ← Mor.seq_assoc _ (window ..).hom, hg',
    Mor.seq_assoc, ← br.mor_seq]
  rw [e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal
