module
public import OAI.NumberTheory.EllipticRank.Flux.Plate
public import OAI.NumberTheory.EllipticRank.Flux.Width
public import OAI.NumberTheory.EllipticRank.HX.Lucid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

/-- Strictified output for this band (unrelated name to `SAM.Port`). -/
structure Port (b : d.Band) extends Plate.Strict b.plate

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

/-- Manifest zone. -/
def read (A : Wire) (x : (p.V.pow A.ix).Sector) : w.K.Zone A := w.pass (A := A) (b.wrap x)

theorem legal_read (A : Wire) :
    Legal (fun x (_ : b.Tight x) => w.read A x) := by
  let k (A : Wire) (U : (b.slot A).Sub) (_ : b.Valid U) := w.pass (A := A) U
  have lk : Legal k := w.legal_pass
  change Legal (fun x (h : b.Tight x) => k A (b.wrap x) h.wrap_valid)
  legal

variable (A) {x y : (p.V.pow A.ix).Sector}

theorem dim_read (hx : b.Tight x) : (w.read A x).dim = b.length x := by
  have e : (w.read A x).dim = b.length (b.release (b.wrap x)) :=
    w.dim_pass (A := A) hx.wrap_valid
  rwa [hx.codes.release] at e

theorem read_inf (hx : b.Tight x) (hy : b.Tight y) :
    w.read A (x ⊓ y) = w.read A x ⊓ w.read A y := by
  rw [read,(hx.codes.inf hy.codes).wrap]
  exact w.pass_inf (A := A) hx.wrap_valid hy.wrap_valid

theorem read_mono (hx : b.Tight x) (hy : b.Tight y) (h : x ≤ y) : w.read A x ≤ w.read A y :=
  inf_eq_left.mp (by rw [← w.read_inf A hx hy,inf_eq_left.mpr h])

theorem read_sup (hx : b.Tight x) (hy : b.Tight y) :
    w.read A (x ⊔ y) = w.read A x ⊔ w.read A y := by
  symm
  apply Zone.eq_of_le_of_dim_ge (sup_le (w.read_mono A hx (hx.sup hy) le_sup_left)
    (w.read_mono A hy (hx.sup hy) le_sup_right))
  have e := Zone.dim_inf_add_sup (w.read A x) (w.read A y)
  rw [← w.read_inf A hx hy,w.dim_read A hx,w.dim_read A hy,w.dim_read A (hx.inf hy),
    ← hx.modular hy] at e
  rw [w.dim_read A (hx.sup hy), add_left_cancel e]

/-- Every zone in compiled HX arises from a tight pair; also in legal families
  with testable index (on this fixed wire). -/
theorem read_onto {T : NSA.Obj.{0}} [Testable T] {U : T → w.K.Zone A} (l : Legal U) :
    ∃ x : T → (p.V.pow A.ix).Sector, Legal x ∧ (∀ t, b.Tight (x t)) ∧ ∀ t, w.read A (x t) = U t := by
  obtain ⟨P,r,s,g⟩ := Testable.exists_retract (A := T)
  obtain ⟨y,ly,v,e⟩ := w.onto (A := fun _ : P => A) (by legal) (V := fun p => U (r p)) (by legal)
  have h t : b.Valid (y (s t)) := v (s t)
  exact ⟨fun t => b.release (y (s t)), by legal,fun t => (h t).2,
    fun t => by rw [read,(h t).1.wrap,e,g]⟩

/-- Whole room on a small wire. -/
@[implicit_reducible]
def room : w.K.Obj := (w.read A (b.n.pow _)).obj

instance whole : Whole (w.room A) where
  den := rfl
  le U := by
    change w.K.Zone A at U
    change U ≤ w.read A (b.n.pow _)
    obtain ⟨x,_,t,e⟩ := w.read_onto A (U := fun _ : fixed Unit => U) (by legal)
    exact (e (std ())).symm.le.trans (w.read_mono A (t _) b.tight_n (t _).2.1)

theorem room_dim : (w.room A).dim = compileScale.res (hcard A.ix) := by
  rw [room,Zone.dim_obj,w.dim_read A b.tight_n,Band.length_n]

/-- Tight pairs pass to zones, viewed as cuts of the whole room. -/
def post (x : (p.V.pow A.ix).Sector) : (w.room A).Sub :=
  (w.room A).subzone (w.read A x)

theorem legal_post :
    Legal (fun x (_ : b.Tight x) => w.post A x) := by
  let k (x) (_ : b.Tight x) := w.read A x
  have lk : Legal k := w.legal_read A
  change Legal (fun x h => (w.room A).subzone (k x h))
  legal

theorem post_n : w.post A (b.n.pow _) = ⊤ := rfl

theorem dim_post (hx : b.Tight x) : (w.post A x).dim = b.length x := by
  rw [post,dim_subzone,w.dim_read A hx]

/-- Width comparison promotes inclusions seen by activation. -/
theorem receive (hx : b.Tight x) (hy : b.Tight y)
    (h : activateScale.Tiny (x.lo.leak y.lo).val) :
    w.post A x ≤ w.post A y := by
  rw [← Sub.zone_le]
  change w.read A x ≤ w.read A y
  rw [← inf_eq_left]
  apply Zone.eq_of_le_of_dim_ge inf_le_left
  rw [← w.read_inf A hx hy,w.dim_read A hx,w.dim_read A (hx.inf hy)]
  apply (hx.inf hy).absorb hx
  simpa only [Sector.lo_inf,Sub.leak,← inf_assoc,inf_idem]

variable {A}

/-- Raw integer matrix action on powers of stock. -/
abbrev run (p : Job m) (f : Little.Arr A B) :=
  Little.run (high z) p.V f

/-- Compiled integer matrix action on rooms (by Little wire maps). -/
def act (f : Little.Arr A B) : w.room A ⟶ₕ w.room B := (w.room A).byMap _ f

theorem moves_run (f : Little.Arr A B) :
    Moves (p.deck A.ix) (p.deck B.ix) (run p f) := Moves.actZ ..

/-- On images, compiled action corresponds to raw action
  followed by joining powered south. -/
theorem post_image (f : Little.Arr A B) (hx : b.Tight x) :
    (w.act f).image (w.post A x) = w.post B (x.image (run p f) ⊔ b.s.pow _) := by
  apply Sub.zone_injective
  rw [act,zone_byMap_image]
  change (w.read A x).image f = w.read B _
  rw [read,read]
  have c : b.Codes ((Little.run (high z) b.tray f).image (b.wrap x))
      (x.image (run p f) ⊔ b.s.pow _) := hx.codes.image f
  rw [c.wrap]
  exact (w.pass_image f hx.wrap_valid).symm

/-- Tightness of image and kernel. -/
theorem io (f : Little.Arr A B) (hx : b.Tight x) :
    b.Tight (x.image (run p f) ⊔ b.s.pow _) ∧
    b.Tight (x ⊓ (b.s.pow _).preimage (run p f)) := by
  have e := b.splice (x := x) (y := b.s.pow _) (moves_run f)
  have g := e.crisp hx.2.2 b.tight_s.2.2
  exact ⟨(hx.codes.image f).of_crisp g.2,(hx.codes.ker f).of_crisp g.1⟩

/-- Kernel accounting from image correspondence and length conservation. -/
theorem dim_kernel (f : Little.Arr A B) (hx : b.Tight x) :
    ((w.post A x) ⊓ (w.act f).ker).dim = b.length (x ⊓ (b.s.pow _).preimage (run p f)) := by
  have e := b.splice (x := x) (y := b.s.pow _) (moves_run f)
  have h := (w.act f).dim_inf_ker_add_image (w.post A x)
  obtain ⟨r,s⟩ := io f hx
  rw [w.post_image f hx,w.dim_post B r,w.dim_post A hx] at h
  have t := e.add hx b.tight_s s r
  rw [Band.length_s,add_zero] at t
  exact add_right_cancel (h.trans t.symm)

@[simp] theorem act_comp {C : Wire} (g : Little.Arr B C) (f : Little.Arr A B) :
    w.act (g.comp f) = (w.act g).comp (w.act f) :=
  byMap_comp (w.room A) (w.room B) (w.room C) f g

@[simp] theorem act_id : w.act (Little.id A) = Hom.id (w.room A) := rfl

@[simp] theorem act_zero : w.act (0 : Little.Arr A B) = 0 := rfl

@[simp] theorem act_add (f g : Little.Arr A B) : w.act (f+g) = w.act f + w.act g :=
  byMap_add (w.room A) (w.room B) f g
