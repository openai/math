module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Plate

/-!
# Impressing raw symmetries

On the indicator loci, gate, slot, and stacking operations act on
cuts by their intended wires. Work at an arbitrary chosen chart.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots} {A B D : c.S.F}
open Chart

namespace Plate
open Wire

def carried (g : A ⟶ᵍ B) (f : A ⟶ᵍ A) : B ⟶ᵍ B :=
  g⁻¹ᵍ ≫ᵍ f ≫ᵍ g

def loop (g : A ⟶ᵍ B) (f : A ⟶ᵍ A) : Wire B Uno Uno :=
  line (Equiv.refl _) fun _ => carried g f

def loops (g : A ⟶ᵍ B) (I : Slots) (f : I → (A ⟶ᵍ A)) : Wire B I I :=
  line (Equiv.refl _) fun i => carried g (f i)

lemma deco_ctrl (I : Slots) (f : I → (A ⟶ᵍ B)) :
    Row.deco (I := I) (J := I) (.refl _) f = c.S.F.ctrl I f :=
  c.S.F.faithful (by simp [Frame.forall_pack, forall_write])

lemma single_act (g : A ⟶ᵍ c.g.R a) (f : A ⟶ᵍ A) (x : c.S.X A) :
    (single g).row (f ▷ᵍ x) = c.S.F.ctrl Uno (fun _ => carried g f) ▷ᵍ (single g).row x := by
  simp only [single, Blocks.ctrl_stack]
  have e : g ≫ᵍ carried g f = f ≫ᵍ g := c.S.F.faithful (by simp [carried])
  simp only [← Web.act_seq,e]

lemma wide_act (g : A ⟶ᵍ c.g.R a) (I : Slots) (f : I → (A ⟶ᵍ A)) (x) :
    (wide g I).row (c.S.F.ctrl I f ▷ᵍ x) =
      c.S.F.ctrl I (fun i => carried g (f i)) ▷ᵍ (wide g I).row x := by
  simp only [wide, ← Web.act_seq]
  congr 1
  exact c.S.F.faithful (by simp [Frame.forall_pack, forall_write, carried])

lemma wide_perm (g : A ⟶ᵍ c.g.R a) (I J : Slots) (e : I ≃ J) (x) :
    (wide g J).row (c.S.F.rowsPerm A I J e ▷ᵍ x) =
      c.S.F.rowsPerm _ I J e ▷ᵍ (wide g I).row x := by
  simp only [wide, ← Web.act_seq]
  congr 1
  exact c.S.F.faithful (by simp [Frame.forall_pack, forall_write])

/-- Erase singleton on the right. -/
def drop (I : Slots) : I × Uno ≃ I := Equiv.prodPUnit _

lemma row_stack (g : A ⟶ᵍ c.g.R a) (I : Slots) (x : I → c.S.X A) :
    (wide g I).row (stack I x) =
      Row.lay (K := I) (J := I) (drop I) (fun i => (single g).row (x i)) := by
  simp only [wide,single,Row.lay,Row.layGate,Web.act_seq]
  rw [Frame.rowsFuse,Blocks.fuse_stack,Frame.rowsPerm,Blocks.perm_stack]
  exact (Row.stack_constant_ctrl I g x).symm

lemma row_stack_wide (g : A ⟶ᵍ c.g.R a) (K I : Slots) (x) :
    (wide g (K.prod I)).row (c.S.F.rowsFuse A K I ▷ᵍ stack K x) =
      Row.lay (K := K) (J := K.prod I) (.refl _) (fun k => (wide g I).row (x k)) := by
  simp only [wide,Row.lay]
  rw [Row.stack_constant_ctrl,← Web.act_seq,← Web.act_seq]
  congr 1
  exact c.S.F.faithful (by simp [Frame.forall_pack, forall_write])

variable [Cell.ExactTheory]

lemma cut_map (p : Plate A a I) (q : Plate B a J)
    {x y} (hx : IsInd x) (hy : IsInd y) {m}
    (e : q.row y = (Chip.map m (p.chip hx)).tile.row (by infer_instance))
    (C : Chart X a I) (F : Chart Y a J) :
    q.cut F y = Ledger.map (C.wire F m) (p.cut C x) :=
  (q.contains F hy).same
    ((p.contains C hx).map (C.shows F m)) (q.chip_eq hy e)

lemma cut_loop (g : A ⟶ᵍ c.g.R a) (C : Chart X a Uno) (f : A ⟶ᵍ A)
    {x} (hx : IsInd x) :
    (single g).cut C (f ▷ᵍ x) =
      Ledger.map (C.wire C (loop g f)) ((single g).cut C x) := by
  refine cut_map _ _ hx ((ind_invariant _).act f hx) ?_ C C
  unfold loop
  rw [Chip.tile_line,Tile.row_act,tile_row]
  erw [deco_ctrl Uno]
  exact single_act g f x

lemma cut_ctrl (g : A ⟶ᵍ c.g.R a) (C : Chart X a I)
    (f : I → (A ⟶ᵍ A)) {x} (hx : IsInd x) :
    (wide g I).cut C (c.S.F.ctrl I f ▷ᵍ x) =
      Ledger.map (C.wire C (loops g I f)) ((wide g I).cut C x) := by
  refine cut_map _ _ hx ((ind_invariant _).act _ hx) ?_ C C
  rw [loops,Chip.tile_line,Tile.row_act,tile_row]
  erw [deco_ctrl I]
  exact wide_act g I f x

lemma cut_perm (g : A ⟶ᵍ c.g.R a) (C : Chart X a I) (F : Chart Y a J)
    (e : I ≃ J) {x} (hx : IsInd x) :
    (wide g J).cut F (c.S.F.rowsPerm A I J e ▷ᵍ x) =
      Ledger.map (C.wire F (fwd _ e)) ((wide g I).cut C x) := by
  refine cut_map _ _ hx ((ind_invariant _).act _ hx) ?_ C F
  rw [Chip.tile_fwd,Tile.row_perm,tile_row]
  exact wide_perm g I J e x

lemma cut_mix (g : A ⟶ᵍ c.g.R a) (C : Chart X a I)
    [DecidableEq I] (f : I.GLQ) {x} (hx : IsInd x) :
    (wide g I).cut C (mix I f x) =
      Ledger.map (C.wire C (mixer _ I f)) ((wide g I).cut C x) := by
  refine cut_map _ _ hx ((ind_invariant _).mix I f hx) ?_ C C
  rw [Chip.row_map_mixer I,tile_row]
  exact (Blocks.mix_act I f g x).symm

lemma cut_lay (K : Slots)
    (p : Plate A a I) (q : Plate B a J) (e : K × I ≃ J)
    {x : K → c.S.X A} (hx : ∀ k, IsInd (x k))
    {y : c.S.X B} (hy : IsInd y)
    (r : q.row y = Row.lay (K := K) (J := J) e (fun k => p.row (x k)))
    (C : Chart X a I) (F : Chart Y a J) :
    q.cut F y = Finset.univ.sup (fun k =>
      Ledger.map (C.wire F (fwd _ (fun i => e (k,i)))) (p.cut C (x k))) := by
  let l (k) (i) := e (k,i)
  have dl : Divides l :=
    { inj := fun _ _ _ h => (Prod.mk.inj (e.injective h)).2
      eq := fun h => (Prod.mk.inj (e.injective h)).1
      cover := by
        intro j
        obtain ⟨⟨k,i⟩,rfl⟩ := e.surjective j
        exact ⟨k,i,rfl⟩ }
  refine (q.contains F hy).same
    (Contains.fsup (fun k => (p.contains C (hx k)).map (C.shows F (fwd _ (l k)))) _) ?_
  rw [← Chip.pack_finite dl]
  apply Chip.test_eq
  intro j
  obtain ⟨k,t⟩ := dl.cover j
  refine ⟨_,_,l k,_,t,?_,Chip.part_pack dl (fun i => p.chip (hx i)) k⟩
  intro _
  rw [tile_row,tile_row,r]
  exact Row.piece_lay (K := K) (I := I) (J := J) e _
    (fun i => (p.ind (hx i)).cap.capped) k

def inc (a : c.g.G) (I : Slots) (i : I) : Wire (c.g.R a) Uno I :=
  fwd _ (fun _ => i)

def pr (a : c.g.G) (I : Slots) (i : I) : Wire (c.g.R a) I Uno :=
  back _ (fun _ => i)

def block (a : c.g.G) (K I : Slots) (k : K) :
    Wire (c.g.R a) I (K.prod I) :=
  fwd _ (fun i => (k,i))

lemma cut_stack (g : A ⟶ᵍ c.g.R a) (C : Chart X a Uno) (F : Chart Y a I)
    {x} (hx : ∀ i, IsInd (x i)) :
    (wide g I).cut F (stack I x) = Finset.univ.sup (fun i =>
      Ledger.map (C.wire F (inc a I i)) ((single g).cut C (x i))) :=
  cut_lay I (single g) (wide g I) (drop I)
    hx ((ind_stack_iff ..).mpr hx) (row_stack g I x) C F

lemma cut_block (g : A ⟶ᵍ c.g.R a) (K : Slots) (C : Chart X a I)
    (F : Chart Y a (K.prod I)) {x} (hx : ∀ k, IsInd (x k)) :
    (wide g (K.prod I)).cut F (c.S.F.rowsFuse A K I ▷ᵍ stack K x) = Finset.univ.sup (fun k =>
      Ledger.map (C.wire F (block a K I k)) ((wide g I).cut C (x k))) :=
  cut_lay K (wide g I) (wide g (K.prod I)) (.refl _) hx
    ((ind_invariant c.S.X).act (c.S.F.rowsFuse A K I) ((ind_stack_iff K x).mpr hx))
    (row_stack_wide g K I x) C F

end Plate
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
