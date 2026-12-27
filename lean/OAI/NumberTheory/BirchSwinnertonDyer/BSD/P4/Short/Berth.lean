module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Iron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Glass

/-!
# Boarding with blank spare

After adjoining a blank spare axis and shrinking the active support,
compare single slots and windows via blank token and splicing.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short.Net
open P2 Log Plus
variable {α I : Type} {b : Budget α} {N : Net b}

abbrev fore (p : N.Ferry) (x : I) (w : N.Fabric I) :=
  p.withAt (old x) (w.reaxis old)

open scoped Kronecker

lemma blank_color (i ℓ g) :
    N.blank.color i ℓ g = (1 : Matrix Unit Unit _) := WOp.mat_id ..

lemma blank_paint (e i ℓ g) :
    N.blank.paint e i ℓ g = (1 : Matrix Unit Unit _) := WOp.mat_id ..

namespace SeatBlank

def join (p : Wrd Unit) (x : I) (w : Wrd I) :
    WW.Weave (1 * (p.reaxis (place x) * w).reaxis old)
      (p.reaxis (place (old x)) * w.reaxis old) :=
  .trans (.lUnit _) (.prod (Fabric.resp (WW.reaxis_reaxis p (place x) old) (.refl _) rfl) (.refl (w.reaxis old)))

variable (p : N.Ferry) (x : I) (w : N.Fabric I)

local notation "l" => N.blank.outer (p.withAt x w)

lemma keys : (l).keys ⊆ (fore p x w).keys := by
  change (fresh '' ∅) ∪ (old '' (p.withAt x w).keys) ⊆ (p.withAt _ _).keys
  rw [p.keys_withAt,p.keys_withAt,Set.image_union,Set.image_singleton,
    Set.image_empty,Set.empty_union]
  exact Set.Subset.refl _

lemma color (i ℓ g) :
    (l).color i ℓ g =
      (1 : Matrix Unit Unit _) ⊗ₖ (fore p x w).color i ℓ g := by
  simp only [fore,Fabric.outer,Ferry.withAt,Ferry.atAxis,
    Fabric.color_times,Fabric.color_reaxis,blank_color]
  rfl

lemma paint (e i ℓ g) :
    (l).paint e i ℓ g =
      (1 : Matrix Unit Unit _) ⊗ₖ (fore p x w).paint e i ℓ g := by
  simp only [fore,Fabric.outer,Ferry.withAt,Ferry.atAxis,
    Fabric.paint_times,Fabric.paint_reaxis,blank_paint]
  rfl

def iron : Iron l (fore p x w) where
  keys := keys ..
  raw i := join (p.word i) x (w.word i)
  dry i := join (p.fabric.dry i) x (w.dry i)
  wash i ℓ g a b := by
    change (fore p x w).color i ℓ g a.2 b.2 = (l).color i ℓ g a b
    rw [color]
    exact (one_mul _).symm
  actor e i ℓ g a b := by
    change (fore p x w).paint e i ℓ g a.2 b.2 = (l).paint e i ℓ g a b
    rw [paint]
    exact (one_mul _).symm

end SeatBlank

variable {K : Type} {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

lemma Ready.on {w : N.Fabric I} {A B : Walls α I} (h : Ready C A w)
    (a : ∀ i, M.Allows (B i)) : Ready C B w :=
  ⟨⟨h.tuned.ok.replace_block a⟩⟩

lemma Ready.extend {w : N.Fabric I} {A : Walls α I} (h : Ready C A w)
    {J : Type} {D : Walls α J} (a : ∀ i, M.Allows (D i)) (e : I ↪ J) :
    Ready C D (w.reaxis e) :=
  ⟨⟨h.tuned.ok.reaxis a fun _ => e⟩⟩

lemma Ready.blank {w : N.Fabric I} {A : Walls α I} (h : Ready C A w)
    {D : Walls α (Plus I)} (a : ∀ i, M.Allows (D i)) :
    Ready C D (N.blank.outer w) :=
  ⟨⟨(h.extend a old).tuned.ok.base_mul .one⟩⟩

variable [Fintype I] [LinearOrder I]
    {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}

def Splice.fore {p : N.Ferry} {x : I} {w : N.Fabric I}
    (d : Foyer Y A D)
    (hv : Ready C Y N.blank) (hw : Ready C A (p.withAt x w))
    (ho : Ready C D (Net.fore p x w)) :
    Splice d hv hw ho :=
  (Splice.outer d hv hw (hw.blank ho.tuned.ok.allows)).change (SeatBlank.iron ..) ho

end BSD.P4.Short.Net

namespace BSD.P4.Short
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

def Window.assemble {C : Type*} [Category* C] {s : Scene C} {K : Type*} [LE K]
    {a b : Window s K} (e : a.wire ≅ b.wire) (g : ∀ i, a.mark i ≅ b.mark i)
    (r : ∀ i, Across e (g i) (a.read i) (b.read i))
    (c : ∀ {i j} (h : i ≤ j), Across (g j) (g i) (a.cut h) (b.cut h))
    (t : ∀ i, (a.lens i).Both (b.lens i) (g i)) : a ≅ b where
  hom := ⟨e.hom, fun i => (g i).hom, fun i => (r i).hom.symm, fun h => (c h).hom.symm,
    fun i => (t i).hom⟩
  inv := ⟨e.inv, fun i => (g i).inv, fun i => (r i).inv.symm, fun h => (c h).inv.symm,
    fun i => (t i).inv⟩
  hom_inv_id := Window.hom_ext e.hom_inv_id fun i => (g i).hom_inv_id
  inv_hom_id := Window.hom_ext e.inv_hom_id fun i => (g i).inv_hom_id

variable {α I : Type} {u : α → ℝ} {ps : List (Cut (Tw u Unit))}
    {qs : List (Cut (Tw u I))} {rs : List (Cut (Tw u (Plus I)))}

lemma Seamless.iold (h : Seamless ps qs rs) (i d) :
    Seamless ps (iarch i d :: qs) (iarch (Plus.old i) d :: rs) := by
  rw [iarch_eq,iarch_eq]; exact h.old ..

lemma Seamless.inew (h : Seamless ps qs rs) (d) :
    Seamless (iarch () d :: ps) qs (iarch Plus.new d :: rs) := by
  rw [iarch_eq,iarch_eq]; exact h.new ..

end BSD.P4.Short

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log Plus
variable {α I K J : Type} [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)} {T : Walls α K}
    {m : α × ℕ → ℕ} {s : Audience N} {w : N.Fabric I} {o : N.Fabric (Plus I)}

abbrev noMark (s : Audience N) : Reading s N.blank.keys [] :=
  (shelter_nil N).pure

structure Berth (c : Cabin M B Y A D) (hw : Ready C A w) (ho : Ready C D o)
    (hm : Many.Fits b.bump m) (s : Audience N) (δ : Amount b) where
  hv : Ready C Y N.blank
  splice : Splice c.foyer hv hw ho
  full : (hv.mural (noMark s) (.fixed (heft _ () δ))).Full
  token : unit N R Y ≅ (lamp hm).obj (N.blank.fixed R Y (heft _ () δ) [])
  brightToken : Mural.unit.Bright ((hv.mural (noMark s) (.fixed (heft _ () δ))).lamp hm) token

variable {c : Cabin M B Y A D} {hw : Ready C A w} {ho : Ready C D o}
    {hm : Many.Fits b.bump m} {δ : Amount b}

namespace Berth

variable (g : Berth c hw ho hm s δ)
    {x x' : N.Weft I} {ps ps' : N.Ps I} {qs qs' : N.Ps (Plus I)}

abbrev Hang (δ : Amount b) (x : N.Weft I) ps qs :=
  Fuse (.fixed (heft _ () δ)) [] x ps (x.hang δ) qs

def load (f : Hang δ x ps qs) :
    w.cell R B x ps ≅ (c.flood hm).obj (o.cell R D (x.hang δ) qs) :=
  (c.latch hw x f.right).symm ≪≫
    c.tensor.iso g.token (.refl _) ≪≫ c.zipper hm g.splice f

lemma load_bright (f : Hang δ x ps qs)
    {p : Reading s w.keys ps} {q : Reading s o.keys qs}
    (full : (hw.mural p x).Full) (r : Together (noMark s) p q) :
    ((c.readyB hw).mural p x).Bright (c.floodMural hm (ho.mural q (x.hang δ)))
      (g.load f) :=
  (c.latch_bright hw _ full).symm.trans
    ((g.brightToken.times c.out (hw.mural p x).bright_refl).trans
      (c.zipper_bright hm g.splice f g.full full r))

lemma load_across (f : Hang δ x ps qs) (f' : Hang δ x' ps' qs')
    (a : Ride R A x ps x' ps') (b : Ride R B x ps x' ps')
    (d : Ride R D (x.hang δ) qs (x'.hang δ) qs') :
    Across (g.load f) (g.load f') (w.ride b) ((c.flood hm).map (o.ride d)) := by
  refine (c.latch_across hw _ _ a b).symm.trans (Across.trans
    (Across.bi c.tensor ?_ (Across.refl (w.ride a)))
    (c.zipper_across hm g.splice f f' (.sub (List.nil_subset _)) a d))
  rw [Fabric.ride,Ride.arrow_id,(lamp hm).map_id]
  exact .id g.token

variable (t : Tier N Φ T B)

def board (f : Hang δ x ps qs) :
    t.station w x ps ≅ (c.next hm t).station o (x.hang δ) qs :=
  t.send.mapIso (g.load f)

lemma across (f : Hang δ x ps qs) (f' : Hang δ x' ps' qs')
    (a : Ride R A x ps x' ps') (b : Ride R B x ps x' ps')
    (d : Ride R D (x.hang δ) qs (x'.hang δ) qs') :
    Across (g.board t f) (g.board t f') (t.hop w b) ((c.next hm t).hop o d) :=
  (g.load_across f f' a b d).map t.send

lemma both (f : Hang δ x ps qs)
    {p : Reading s w.keys ps} {q : Reading s o.keys qs}
    (full : (hw.mural p x).Full) (r : Together (noMark s) p q) :
    ((c.readyB hw).look t p x).Both (ho.look (c.next hm t) q (x.hang δ))
      (g.board t f) :=
  (g.load_bright f full r).lens t


lemma empty (x : N.Weft I) : Hang δ x [] [] :=
  ⟨N.secure_nil,N.secure_nil,N.secure_nil,fun _ => rfl,.nil⟩

lemma marked (x : N.Weft I) (i d) :
    Hang δ x [iarch i d] [iarch (old i) d] :=
  ⟨N.secure_nil,N.secure_one _,N.secure_one _,fun _ => rfl,.iold .nil _ _⟩

variable [Preorder J] {L : Stencil s I} {L' : Stencil s (Plus I)}
    {i : I} {l : Schedule b.bump J}

def window
    (u : Glass L w.keys [] (l.cuts i))
    (v : Glass L' o.keys [] (l.cuts (old i)))
    (same : ∀ i a, Seamless [] (L.panel i a).cuts (L'.panel i a).cuts)
    (full : ∀ j, (hw.mural (u j).read x).Full) :
    (c.readyB hw).window t u x ≅ ho.window (c.next hm t) v (x.hang δ) :=
  Window.assemble (g.board t (empty x)) (fun j => g.board t (marked x i (l j)))
    (fun _ => g.across t _ _ (.openCut _) (.openCut _) (.openCut _))
    (fun h => g.across t _ _ (.snip ((l.cuts i).monotone h)) _ _)
    (fun j => g.both t _ (full j) fun k a => (same k a).iold i (k.dur (l j)))

end Berth

lemma Berth.fore {p : N.Ferry} {x : I}
    (c : Cabin M B Y A D)
    (hw : Ready C A (p.withAt x w)) (ho : Ready C D (Net.fore p x w))
    (hm : Many.Fits b.bump m) (s : Audience N)
    (eq : ∀ i, (m i : ℝ) * δ i = R.b) :
    Nonempty (Berth c hw ho hm s δ) :=
  let v := N.blank_ready C c.allowsY
  let ⟨full,_,bright⟩ := blank_token v (heft _ () δ) hm (by simpa using eq) s
  ⟨⟨v,.fore c.foyer _ _ _, full,_,bright⟩⟩

end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
