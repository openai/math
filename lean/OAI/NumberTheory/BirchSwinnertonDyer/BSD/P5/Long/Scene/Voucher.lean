module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Canopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Booth.Dock

/-!
# Vouchers after enlargement

Probe canopy. Relay resets lift to the wide test. For
every paid j, the step can leave at the end a voucher:
a difference of resets on yⱼ, with attachments at this
page. This follows because all later steps can be taken
to preserve these y-vertices and their attachments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory P3.Stars P4

open Rack

variable (s : Scene)

@[instance_reducible]
def roof : s.Canopy where
  c := s.g.probe
  bare := s.base
  knot := s.g.middle
  gate := s.g.wetGate
  fresh _ := s.g.sheet_aux _ _
  broad := s.g.shape.Y_mass
  style := .aux
  stock := s.g.market_stock (Setting.in_next _)

def task (r : s.Node) : s.roof.Work where
  r _ := r
  pool := Finset.univ.filter (s.job r)
  ne h _ := (Finset.mem_filter.mp h).2.2
  job {j} h := s.g.market_ok j.property r.property
    (Subtype.coe_injective.ne (Finset.mem_filter.mp h).2.2)

lemma task_pool (r j) :
    j ∈ (s.task r).pool ↔ s.job r j := by simp [task]

lemma erase_sec (A : s.Region) (u j) :
    IsSector ((s.roof.panel u).face.erase (s.aux j)) A.set :=
  A.sec.mono fun _ hv => Finset.mem_erase.mpr
    ⟨ne_of_mem_of_not_mem hv (s.roof.fresh j),(s.roof.sprout ..).sub hv⟩

variable {s} {p : Page} {k : ℕ}

namespace Path

def coin (w : s.Path k) (i : Fin (k-1)) := w.r i

variable {w : s.Path k}

lemma Simple.coin_inj (h : w.Simple) : Function.Injective w.coin :=
  fun _ _ e => Fin.ext (h.inj (by omega) (by omega) e)

end Path

lemma nprod_fin {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n+1) → M) (c : NComm f) :
    nprod Finset.univ f = f 0 * nprod Finset.univ (fun i => f (Fin.succ i)) := by
  have e : Finset.univ = insert 0 ((Finset.univ : Finset (Fin n)).image Fin.succ) := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp
  rw [e,nprod_insert c (by simp),nprod_image c (Fin.succ_injective _).injOn]
namespace Booth

variable {C : Type*} [Category* C] [Preadditive C]
  (b : s.Booth C)

def lift : b.X ⟶ b.Y.obj s.roof.wide := s.roof.grow b.Y

def view (A : s.Region) : End (b.Y.obj s.roof.wide) :=
  b.Y.cut s.roof.wide A.set

lemma lift_cut (A) : Links b.lift (b.cut A) (b.view A) :=
  b.laws.toLaws.cut_arr _ A.sec

lemma lift_reset (r j) :
    Links b.lift (b.reset r j) ((s.task r).move b.Y j) := by
  by_cases h : s.job r j
  · let e := SharedCat.Adds.of_mem j.property
    rw [b.reset_eq h e (erased h.2)]
    exact (s.task r).via b.laws ((s.task_pool ..).mpr h) (s.g.market_graft e)
  rw [b.reset_no h,(s.task r).move_off _ (mt (s.task_pool ..).mp h)]
  exact (Limits.zero_comp ..).trans (Limits.comp_zero ..).symm

lemma lift_rinse (r I) :
    Links b.lift (b.rinse r I) ((s.task r).rain b.Y I) :=
  Links.nprod fun j _ => Links.sub .one (b.lift_reset r j)

/-- A voucher (difference of resets), given a gate. -/
def note (d : s.roof.rack.Test) (G) (i r j) :=
  click b.Y d (s.hinge G i j) - click b.Y d (s.hinge G r j)

def wide (i r j) := b.note s.roof.wide s.g.wetGate i r j

def pack (w : s.Path k) :=
  nprod Finset.univ fun m : Fin (k-1) =>
    b.wide (w.r (m.val+2)) (w.r (m.val+1)) (w.coin m)

variable {i r j j' : s.Node} {d : s.roof.rack.Test} {G H : Gate}

lemma lift_pay (hi : s.job i j) (hr : s.job r j) :
    Links b.lift (b.reset i j - b.reset r j)
      (b.wide i r j * click b.Y s.roof.wide (s.wing j)) := by
  have l := (b.lift_reset i j).sub (b.lift_reset r j)
  rw [Canopy.Work.move, Canopy.Work.move,
    (s.task i).back_eq _ ((s.task_pool ..).mpr hi),
    (s.task r).back_eq _ ((s.task_pool ..).mpr hr),← sub_mul] at l
  exact l

lemma commute_hinge {q} (ne : j ≠ j') :
    Commute (b.note d G i r j) (click b.Y d (s.hinge H q j')) :=
  Commute.sub_left (click_comm b.laws (apart_hinge ne))
    (click_comm b.laws (apart_hinge ne))

lemma commute_note {i' r'} (ne : j ≠ j') :
    Commute (b.note d G i r j) (b.note d H i' r' j') :=
  Commute.sub_right (b.commute_hinge ne) (b.commute_hinge ne)

lemma commute_wing (ne : j ≠ j') (ni : i ≠ j') (nr : r ≠ j') :
    Commute (b.note d G i r j) (click b.Y d (s.wing j')) :=
  Commute.sub_left (click_comm b.laws (apart_cross ne ni))
    (click_comm b.laws (apart_cross ne nr))

lemma note_view (A : s.Region) (i r j) :
    Commute (b.wide i r j) (b.view A) :=
  .sub_left (click_cut b.laws (s.erase_sec ..)) (click_cut b.laws (s.erase_sec ..))

lemma pack_push {w : s.Path (k+1)} {v} (h : (w.push v).Simple) :
    b.pack (w.push v) = b.wide (w.r 1) (w.r 0) v.2 * b.pack w := by
  unfold pack
  erw [nprod_fin (n := k) _]
  swap; · exact fun _ _ ne => b.commute_note (h.coin_inj.ne ne)
  simp only [Path.coin,Fin.val_zero,Fin.val_succ]
  simp only [show ∀ m, m+1+2=m+2+1 from fun _ => rfl,Path.r_push,Path.here_push]
  rfl

lemma pack_view (A : s.Region) (w : s.Path k) :
    Commute (b.pack w) (b.view A) :=
  .nprod_left fun _ _ => b.note_view ..

variable {w : s.Path k}

lemma pack_wing (hj : j ∈ w.todo) :
    Commute (b.pack w) (click b.Y s.roof.wide (s.wing j)) :=
  .nprod_left fun _ _ =>
    b.commute_wing (Path.fresh hj _) (Path.fresh hj _) (Path.fresh hj _)

variable {b} {x : b.Op}
private lemma forward {f : b.Op} {g v : End (b.Y.obj s.roof.wide)} {z}
    (l : Links b.lift f (v*g))
    (sq : x ≫ b.lift = z ≫ b.pack w) (comm : Commute (b.pack w) g) :
    (f*x) ≫ b.lift = (z ≫ g) ≫ (v*b.pack w) := by
  change (x ≫ f) ≫ _ = _ ≫ b.pack w ≫ v
  have l' : f ≫ b.lift = b.lift ≫ g ≫ v := l
  have e : b.pack w ≫ g = g ≫ b.pack w := comm.symm
  rw [Category.assoc,l', ← Category.assoc,sq,Category.assoc,
    ← Category.assoc _ g,e,Category.assoc,Category.assoc]

lemma voucher (h : b.walk p w ≠ 0) :
    ∃ z, b.root p w ≫ b.lift = z ≫ b.pack w := by
  induction k with
  | zero =>
    have : b.pack w = 𝟙 _ := nprod_empty
    simp [this]
  | succ k ih =>
    cases k
    · have : b.pack w = 𝟙 _ := nprod_empty
      simp [this]
    obtain ⟨u,v,rfl⟩ := Path.cases_push w
    obtain ⟨z,sq⟩ := ih (tail_ne h)
    let A := s.door p v.1 (u.r 0) v.2
    have job := leap_job h
    have l := (b.lift_cut A).mul (b.lift_pay ⟨job.1,Path.fresh (fresh h) 1⟩ job)
    rw [(b.note_view ..).symm.left_comm] at l
    rw [root_push,fare,prev,_root_.ite_eq_right (Nat.succ_ne_zero _),b.pack_push (simple h)]
    exact ⟨_,forward l sq ((b.pack_view ..).mul_right (b.pack_wing (fresh h)))⟩

/-! ### Conversion after shrinking -/

end Booth

lemma panel_hinge {u : s.Node → s.roof.Shade} {G : Gate} {j}
    (h : Guard (G.wind s.g.shape.V) (s.g.W .head) (u j).w) (i) :
    (s.hinge G i j).Ok s.g.W (s.roof.panel u) where
  leaf := s.roof.leaf _ _
  attach := (s.roof.sprout ..).sub (s.here _)
  ne := (s.aux_axis _ _).symm
  center e := (s.g.ordinary_probe _ e).elim
  cover _ := by
    dsimp only [hinge,axis]
    rw [s.roof.sprig_new, (s.roof.sprout ..).wind (s.g.market_leaf i.property)]
    exact h

lemma wet_hinge (s : Scene) (i j) : (s.hinge s.g.wetGate i j).Ok s.g.W s.roof.wide :=
  panel_hinge s.g.middle_head i

namespace Booth

variable {C : Type*} [Category* C] [Preadditive C] (b : s.Booth C)
  {u : s.Node → s.roof.Shade} {A : s.Region} {G : Gate} {i r j : s.Node}

/-- Passage from wide into sector on shrunken panel. -/
def path (u : s.Node → s.roof.Shade) (A : s.Region) :
    b.Y.obj s.roof.wide ⟶ b.Y.obj (s.roof.panel u) :=
  b.Y.arr (s.roof.shrink u).le ≫ b.Y.cut _ A.set

lemma path_cut (u A) : b.path u A ≫ b.Y.cut _ A.set = b.path u A := by
  rw [path,Category.assoc,b.laws.toLaws.cut_idem (A.sec.mono (s.roof.sprout ..).sub)]

lemma lift_path {x : b.Op} (t : b.At A x) (u) :
    x ≫ b.lift ≫ b.path u A = x ≫ b.Y.arr (s.roof.grows u Finset.univ).le := by
  have e : x ≫ b.Y.cut s.roof.bare A.set = x := t
  erw [lift,path,Canopy.grow,b.laws.toLaws.arr_arr_assoc,b.laws.arr_cut _ A.sec,
    ← Category.assoc,e]

lemma path_click
    (h : Guard (G.wind s.g.shape.V) (s.g.W .head) (u j).w)
    (wet : A.set ⊆ (s.wet i).set)
    (sub : A.set ⊆ G.region s.roof.rack (s.axis i)) :
    Links (b.path u A) (click b.Y s.roof.wide (s.hinge s.g.wetGate i j))
      (click b.Y (s.roof.panel u) (s.hinge G i j)) := by
  have w : (s.hinge G i j).Ok s.g.W s.roof.wide :=
    panel_hinge (h.mono (u j).le) i
  have hs := A.sec.mono s.roof.wide_broad.sub
  rw [click_eq _ (s.wet_hinge ..),click_eq _ (panel_hinge h i),Links,path,
    b.laws.arr_cut _ hs]
  erw [Ticket.reset_change_gate_assoc (G := G) b.laws _ w (s.erase_sec ..) wet sub,
    Ticket.reset_cut_assoc b.laws _ (s.erase_sec ..),
    Ticket.reset_arr b.laws _ (panel_hinge h i) (s.roof.shrink _),
    Category.assoc]

lemma path_cancel
    (h : Guard (G.wind s.g.shape.V) (s.g.W .head) (u j).w)
    (sub : A.set ⊆ G.region s.roof.rack (s.axis r)) (i) :
    b.path u A ≫ click b.Y (s.roof.panel u) (s.hinge G i j) ≫
      click b.Y (s.roof.panel u) (s.hinge G r j) =
    b.path u A ≫ click b.Y (s.roof.panel u) (s.hinge G i j) := by
  rw [path,click_eq _ (panel_hinge h i),click_eq _ (panel_hinge h r),
    Ticket.reset_same b.laws (panel_hinge h i) (panel_hinge h r) rfl,Category.assoc,Category.assoc,
    ← Ticket.reset_cut_assoc b.laws _ (s.erase_sec ..)]
  erw [(b.laws.toLaws.proj _).comp_of_subset
      (A.sec.mono (s.roof.sprout ..).sub) (panel_hinge h r).sector sub,
    Ticket.reset_cut b.laws _ (s.erase_sec ..)]

def gap (u) (G) (i j) := 1 - click b.Y (s.roof.panel u) (s.hinge G i j)

/-- Voucher factors through complementary reset, on the sector. -/
lemma path_wide
    (h : Guard (G.wind s.g.shape.V) (s.g.W .head) (u j).w)
    (wi : A.set ⊆ (s.wet i).set) (wr : A.set ⊆ (s.wet r).set)
    (si : A.set ⊆ G.region s.roof.rack (s.axis i)) (sr : A.set ⊆ G.region s.roof.rack (s.axis r)) :
    Links (b.path u A) (b.wide i r j)
      (b.note (s.roof.panel u) G i r j * b.gap u G i j) := by
  have l : Links (b.path u A) (b.wide i r j) (b.note _ G i r j) :=
    (b.path_click h wi si).sub (b.path_click h wr sr)
  rw [Links,l,gap,mul_sub,mul_one]
  have z : b.path u A ≫ (b.note _ G i r j * click b.Y _ (s.hinge G i j)) = 0 := by
    change b.path u A ≫ click b.Y _ (s.hinge G i j) ≫ b.note _ G i r j = 0
    erw [note,Preadditive.comp_sub,Preadditive.comp_sub,
      b.path_cancel h sr,b.path_cancel h si,sub_self]
  symm
  erw [Preadditive.comp_sub,z,sub_zero]

end Booth

namespace Path

lemma wet (w : s.Path k) (p m) :
    (w.trace p).set ⊆ (s.wet (w.r m)).set :=
  fun _ t => running_wet (run (on_trace t m))

end Path
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
