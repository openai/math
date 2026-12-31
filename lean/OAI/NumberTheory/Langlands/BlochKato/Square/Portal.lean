module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Link
public import OAI.NumberTheory.Langlands.BlochKato.Square.Source
public import OAI.NumberTheory.Langlands.BlochKato.Square.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeamsMap

/-!
# Opening a corner
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

open Mark

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {K K' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width} {x y z : Fronds A}
variable {B : Surface G}
variable {p : Nat.Primes} {T : Source A B}

structure Portal (T : Source A B) (p : Nat.Primes) where
  target : Space
  slots : Slots G ι target
  setup : Setup slots
  link : Link A slots
  src : Source slots (B.corner p)
  axis (x : _) (P : _) :
    link.f (T.sp.axis x P) = src.sp.axis (B.pushSide p x) P
  contact : Spines.Contact B p src.sp

attribute [instance] Portal.setup

namespace Portal

theorem exists_portal (e : T.sp.Opening p) : Nonempty (Portal T p) := by
  have pay : Payload e.slots (B.corner p).score := {
    toScene := e.scene
    sound := T.pay.sound
    tallies := by rw [e.slots_eq,A.number_map];exact T.pay.tallies
  }
  exact ⟨⟨_,_,pay.setup,⟨e.inc,e.slots_eq.symm⟩,⟨e.spines,pay⟩,
    fun _ _ => (e.push ..).symm,e.contact⟩⟩

variable (r : Portal T p)

theorem rel_mark (d) :
    r.link.Rel (shadow (T.mark d)) (shadow (r.src.mark (B.push p d))) := by
  intro P i
  simp only [ev_shadow,Post.compound,Post.axis,Source.mark,B.push_age,B.push_side,
    ← r.axis,Link.f,Cut.map_sup,Post.map_cyl,
    Post.map_triAge r.link.e.cut_isometry.continuous,r.link.eqn]

theorem lift_nonneg {d : B.D.pr} (h : 0 ≤ d) : 0 ≤ B.pushP p d :=
  (B.push p).nonneg h

theorem mark_shift {y : Fronds r.slots} {d : B.D.pr} (hd : 0 ≤ d) :
    r.link.Rel (shear (T.admit_mark hd) x)
      (shear (r.src.admit_mark (lift_nonneg hd)) y) ↔ r.link.Rel x y := by
  refine r.link.shear_rel _ _ ?_ (r.rel_mark d)
  rw [T.load_mark hd, r.src.load_mark (lift_nonneg hd),Surface.coe_pushP,B.deg_push]

def push (m : T.C.P) : r.src.C.P :=
  (⟨B.pushP p m.1.val,lift_nonneg m.1.prop⟩,m.2)

theorem ink {d : B.D.pr} (hd : 0 ≤ d) :
    r.src.orchard.A.ink (B.pushP p d) = r.push (T.orchard.A.ink d) := by
  change r.src.ink _ = r.push (T.ink d)
  rw [r.src.ink_eq (lift_nonneg hd),T.ink_eq hd];rfl

theorem shift (m : T.C.P) (x y) :
    r.link.Rel (T.C.shift m x) (r.src.C.shift (r.push m) y) ↔ r.link.Rel x y := by
  rcases m with ⟨⟨d,h⟩,F⟩
  change r.link.Rel
    (shear ((T.admit_mark h).add (.tickets F)) x)
    (shear ((r.src.admit_mark (lift_nonneg h)).add (.tickets F)) y) ↔ _
  rw [shear_add (T.admit_mark h) (.tickets _),
    shear_add (r.src.admit_mark (lift_nonneg h)) (.tickets _),r.mark_shift h,r.link.ticket_rel]

def visible : Palette r.src.C B.D where
  ink d := r.src.palette.ink (B.pushP p d)
  zero := by rw [map_zero,r.src.palette.zero]
  add h k := by rw [map_add,r.src.palette.add (lift_nonneg h) (lift_nonneg k)]
  wt h := by rw [r.src.palette.wt (lift_nonneg h),Surface.coe_pushP,Surface.deg_push]

theorem spans : r.visible.Spans := by
  intro d e h k l
  change r.src.C.shift (r.src.palette.ink (B.pushP p (d+e))) _ = _
  rw [map_add]
  refine r.src.spans (lift_nonneg h) (lift_nonneg k) ?_
  simp only [Surface.coe_pushP, ← map_inf,l,map_zero]

def mirror : Mirror T.orchard r.src.orchard.R where
  rel := r.link.Rel
  sup := r.link.sup
  inf := r.link.inf
  mask_rel u := r.link.mask_rel u
  gap_rel := r.link.rel_gap
  push := r.push
  shift := r.shift
  visible := r.visible
  ink := r.ink
  rich := Palette.rich r.src.book.action r.spans
  scalar d := ⟨_,r.rel_mark d,r.src.orchard.natural _⟩

end Portal

variable (α : Actuator S)

private theorem tap_read (T : Source A B) (c : Circuit) (u x) :
    tap α c (T.orchard.R.read u x) = T.orchard.R.read u (tap α c x) := by
  let := tapAction (A:=A) α
  let e : Fronds A ≃o Fronds A :=
    { MulAction.toPerm c with map_rel_iff' := (click α c).turn_le .. }
  exact T.book.action.read_iso e ((click α c).turn_gap)
    (fun m => (click α c).turn_shear (T.book.ok m)) (fun _ _ _ _ _ => assay_knob _) u x

private theorem tap_nat (c : Circuit) (h : T.orchard.R.Natural x) :
    T.orchard.R.Natural (tap α c x) := by
  intro u hu
  rw [← tap_read]
  exact ((click α c).turn_le ..).mpr (h hu)

private theorem smul_nat (g : Sym) (h : T.orchard.R.Natural x) :
    T.orchard.R.Natural (g • x) := by
  intro u hu
  change T.book.action.reader.read _ _ ≤ _
  rw [← T.book.action.smul_read]
  exact (rewire A g).monotone (h hu)

structure Ready (L : Grove T.orchard) : Prop where
  nom (g : Sym) {x : Fronds A} (h : x ∈ L.sub) : g • x ∈ L.sub
  tapped (c : Circuit) {x : Fronds A} (h : x ∈ L.sub) : tap α c x ∈ L.sub
  wash_mem (u : Pigment S) : wash A u ∈ L.sub

theorem ready_all (T : Source A B) : Ready α T.orchard.allNatural := by
  constructor
  · simp_rw [T.orchard.mem_allNatural]
    exact fun g _ => smul_nat g
  · simp_rw [T.orchard.mem_allNatural]
    exact fun c _ => tap_nat α c
  · exact fun u => (T.orchard.mem_allNatural _).mpr (T.book.natural_wash u)

abbrev Album (T : Source A B) := ∀ p : B.good, Portal T p.val

variable (r : Album T)

abbrev Album.grove : Grove T.orchard :=
  T.orchard.mirrored (c := fun p => (r p).src.C) (r := fun p => (r p).src.orchard.R)
    (fun p => (r p).mirror)

theorem Album.ready : Ready α r.grove where
  nom g _ h := ⟨smul_nat g h.1,fun p =>
    let ⟨_,i,j⟩ := h.2 p
    ⟨_,(r p).link.smul g i,smul_nat g j⟩⟩
  tapped c _ h := ⟨tap_nat α c h.1,fun p =>
    let ⟨_,i,j⟩ := h.2 p
    ⟨_,(r p).link.click_rel α c i,tap_nat _ c j⟩⟩
  wash_mem u := ⟨T.book.natural_wash u,fun p =>
    ⟨_,(r p).link.wash_rel _,(r p).src.book.natural_wash _⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Square
