module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Padding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic

/-!
# Interaction assay

Section convention here: `pass u v x y z` iff at widths u,v the product
of x,y is contained in z. Only apart additivity is required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

structure Interaction (C : Canopy) [MulAction Sym C.Crown] where
  supported (x : C.Crown) : Supported x
  smul_gap (g : Sym) (x y : C.Crown) (w) :
    gap ((g • x) w) ((g • y) w) = gap (x w) (y w)
  smul_shift (g : Sym) (p x) : g • C.shift p x = C.shift p (g • x)
  pass : Width → Width → C.Crown → C.Crown → C.Crown → Prop
  comm {u v x y z} : pass u v x y z ↔ pass v u y x z
  mono {u v} {x y z x' y' z' : C.Crown} :
    x' u ≤ x u → y' v ≤ y v → z (u+v) ≤ z' (u+v) → pass u v x y z → pass u v x' y' z'
  bot {u v} {x y z : C.Crown} : x u = ⊥ → pass u v x y z
  sup {u v x s y z} : pass u v x y z → pass u v s y z →
    Apart x y → Apart s y → pass u v (x ⊔ s) y z
  inf {u v x y} {ι : Type} {z : ι → C.Crown} :
    (∀ i, pass u v x y (z i)) → pass u v x y (⨅ i, z i)
  move {u v x y z} (p) :
    pass (u+C.wt p) v (C.shift p x) y (C.shift p z) ↔ pass u v x y z
  smul (g : Sym) {u v x y z} :
    pass u v (g • x) (g • y) (g • z) ↔ pass u v x y z
  path : GaugePath C
  payout {u x z} (n) : pass u (C.wt (path.small n)) x ⊤ z →
    C.shift (path.small n) x (u + C.wt (path.small n)) ≤ z (u + C.wt (path.small n))

namespace Interaction

variable {C : Canopy} [MulAction Sym C.Crown] (I : Interaction C)
variable {u v : Width} {x s y t z : C.Crown}

/-- Hold the second width fixed and collect the least output. -/
def out (v : Width) (x y : C.Crown) : C.Crown :=
  ⨅ z : {z // ∀ u, I.pass u v x y z}, z.val

theorem pass_out (u v x y) : I.pass u v x y (I.out v x y) :=
  I.inf (fun z => z.property u)

theorem out_le : I.out v x y ≤ z ↔ ∀ u, I.pass u v x y z :=
  ⟨fun h _ => I.mono le_rfl le_rfl (h _) (I.pass_out ..),
    fun h => iInf_le (fun z : {z // ∀ u, I.pass u v x y z} => z.val) ⟨z,h⟩⟩

theorem top : I.pass u v x y ⊤ := (I.out_le.mp le_top) u

theorem inf₂ (m : I.pass u v x y z) (n : I.pass u v x y t) :
    I.pass u v x y (z ⊓ t) := by
  rw [inf_eq_iInf]
  exact I.inf (by rintro (_|_) <;> simp [m,n])

theorem out_mono (h : x ≤ s) (k : y v ≤ t v) : I.out v x y ≤ I.out v s t :=
  I.out_le.mpr fun _ => I.mono (h _) k le_rfl (I.pass_out ..)

theorem out_bot : I.out v ⊥ y = ⊥ :=
  le_bot_iff.mp (I.out_le.mpr fun _ => I.bot rfl)

theorem out_sup (h : Apart x y) (k : Apart s y) :
    I.out v (x ⊔ s) y = I.out v x y ⊔ I.out v s y := by
  apply le_antisymm
  · exact I.out_le.mpr fun u => I.sup (I.out_le.mp le_sup_left u)
      (I.out_le.mp le_sup_right u) h k
  · exact sup_le (I.out_mono le_sup_left le_rfl) (I.out_mono le_sup_right le_rfl)

theorem out_sup_right (h : Apart y x) (k : Apart t x) :
    I.out v x (y ⊔ t) = I.out v x y ⊔ I.out v x t := by
  apply le_antisymm
  · exact I.out_le.mpr fun u => I.comm.mpr (I.sup
      (I.comm.mp (I.out_le.mp le_sup_left u))
      (I.comm.mp (I.out_le.mp le_sup_right u)) h k)
  · exact sup_le (I.out_mono le_rfl le_sup_left) (I.out_mono le_rfl le_sup_right)

theorem out_move (p) : I.out v (C.shift p x) y = C.shift p (I.out v x y) := by
  apply le_antisymm
  · refine I.out_le.mpr fun u => ?_
    rw [← sub_add_cancel u (C.wt p)]
    exact (I.move p).mpr (I.pass_out ..)
  · refine (C.gc p _ _).mpr (I.out_le.mpr fun u => (I.move p).mp ?_)
    rw [C.shift_pull]
    exact I.inf₂ (I.pass_out ..) ((I.move p).mpr I.top)

theorem move_right (p) :
    I.pass u (v+C.wt p) x (C.shift p y) (C.shift p z) ↔ I.pass u v x y z := by
  rw [I.comm, I.move, I.comm]

theorem out_move_right (p) :
    I.out (v+C.wt p) x (C.shift p y) = C.shift p (I.out v x y) := by
  apply le_antisymm
  · exact I.out_le.mpr fun _ => (I.move_right p).mpr (I.pass_out ..)
  · refine (C.gc p _ _).mpr (I.out_le.mpr fun u => (I.move_right p).mp ?_)
    rw [C.shift_pull]
    exact I.inf₂ (I.pass_out ..) ((I.move_right p).mpr I.top)

theorem out_here (h : Here u x) : Here (u+v) (I.out v x y) := by
  refine (here_spot (u+v) ⊤).mono (I.out_le.mpr fun w => ?_)
  rcases eq_or_ne w u with rfl|ne
  · exact I.mono le_rfl le_rfl (by rw [spot_at]) I.top
  · exact I.bot (h ne)

/-- Width-local order isomorphism from the action. -/
def perm (I : Interaction C) (g : Sym) : C.Crown ≃o C.Crown where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro a b
    show (∀ w, (g • a) w ≤ (g • b) w) ↔ ∀ w, a w ≤ b w
    exact forall_congr' fun w => by rw [← gap_eq_zero, I.smul_gap, gap_eq_zero]

include I

theorem smul_top (g : Sym) : g • (⊤ : C.Crown) = ⊤ := map_top (I.perm g)

theorem smul_eq (g : Sym) :
    (g • x) u = (g • s) u ↔ x u = s u := by
  simp only [le_antisymm_iff, ← gap_eq_zero, I.smul_gap]

theorem smul_mask (g : Sym) (m : Set Width) :
    g • mask m x = mask m (g • x) := by
  funext w
  by_cases h : w ∈ m
  · rw [mask_in h, I.smul_eq, mask_in h]
  · have e : g • (⊥ : C.Crown) = ⊥ := map_bot (I.perm g)
    rw [mask_out h, ← Pi.bot_apply w, ← e, I.smul_eq, mask_out h, Pi.bot_apply]

theorem apart_top : Apart x (⊤ : C.Crown) :=
  (I.supported x).apart (.of_fixed I.smul_top)

def first (I : Interaction C) : FirstRead C where
  raw e := ⟨fun x => I.out e x ⊤, I.out_bot,
    fun _ _ => I.out_sup I.apart_top I.apart_top, fun _ _ h => I.out_here h⟩
  comm _ p _ := I.out_move p
  move e p x := by
    change C.shift p (I.out e x ⊤) ≤ I.out _ x ⊤
    rw [← I.out_move_right]
    exact I.out_mono le_rfl le_top
  path := I.path
  gauge n x w := by
    rw [← sub_add_cancel w (C.wt (I.path.small n))]
    exact I.payout n (I.pass_out ..)

abbrev reader (I : Interaction C) := I.first.reader

theorem apart_shift_top (p) : Apart (C.shift p ⊤) x :=
  (I.apart_top.map (C.shift p) (fun g => (I.smul_shift g p ⊤).symm)).symm

/-- Exterior split on any principal inequality at the given width. -/
theorem split (p q r : C.P) (w : Width)
    (h : ∀ d, Wide d →
      C.shift p ⊤ (w+d) ≤ C.shift q ⊤ (w+d) ⊔ C.shift r ⊤ (w+d)) (x) :
    C.shift p (I.reader.read (w-C.wt p) x) ≤
      C.shift q (I.reader.read (w-C.wt q) x) ⊔ C.shift r (I.reader.read (w-C.wt r) x) := by
  apply I.first.cover
  intro d hd x
  have e (p) : C.shift p (I.first.raw (w-C.wt p+d) x) = I.out (w+d) x (C.shift p ⊤) := by
    rw [sub_add_eq_add_sub, show I.first.raw _ x = I.out (w+d-C.wt p) x ⊤ from rfl,
      ← I.out_move_right, sub_add_cancel]
  rw [e,e,e, ← I.out_sup_right (I.apart_shift_top q) (I.apart_shift_top r)]
  exact I.out_mono le_rfl (h d hd)

theorem read_iso (e : C.Crown ≃o C.Crown)
    (hg : ∀ x y w, gap (e x w) (e y w) = gap (x w) (y w))
    (hs : ∀ p x, e (C.shift p x) = C.shift p (e x))
    (h : ∀ u v x y z, I.pass u v (e x) (e y) (e z) ↔ I.pass u v x y z)
    (v x) : e (I.reader.read v x) = I.reader.read v (e x) := by
  symm
  apply I.first.read_iso e hg (fun p x => (hs p x).symm)
  intro w y
  change I.out w (e y) ⊤ = e (I.out w y ⊤)
  apply eq_of_forall_ge_iff
  rintro z
  obtain ⟨z,rfl⟩ := e.surjective z
  rw [e.le_iff_le,I.out_le,I.out_le]
  exact forall_congr' fun u => by simpa using h u w y ⊤ z

theorem smul_read (g : Sym) (v x) :
    g • I.reader.read v x = I.reader.read v (g • x) :=
  I.read_iso (I.perm g) (I.smul_gap g) (I.smul_shift g) (fun _ _ _ _ _ => I.smul g) v x

theorem natural (x) (h : ∀ u v, I.pass u v x ⊤ x)
    (k : ∀ p, C.shift p x = x ⊓ C.shift p ⊤) : I.reader.Natural x :=
  I.first.natural x (fun {_} _ => I.out_le.mpr (fun u => h u _)) k

end Interaction

end OAI.NumberTheory.Langlands.BlochKato.Square
