module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.DomesticBase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Post

/-!
# Charge post
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

namespace Trail
variable (c : a.Trail)

open Porch

namespace Route
variable {c} (r : c.Route)

abbrev payD := c.displayCase.seq r.F
abbrev payA (s : c.Shop) := s.cabinet.seq r.G

lemma fareD : Fare r.payD :=
  Fare.incl.via r.exactF r.sizeF

lemma fareA (s : c.Shop) : Fare (r.payA s) :=
  s.fare.via r.exactG r.sizeG

variable (v : a.Porcelain) (s : c.Shop)
variable {x y z t : Sheet a.engine.N D} {x' y' z' t' : Sheet c.engine.N D}

abbrev tallyD (x : Sheet a.engine.N D) :
    Voucher r.F (c.mulberry x) (r.payD (c.left.obj x)) :=
  r.native (c.mulberry x)

abbrev tallyA (h : c.Sold x x') :
    Voucher r.F (c.mulberry x) (r.payA s (c.reader.obj x')) :=
  r.bill (v.charge c h.left) (h.chick s)

def check (h : c.Sold x x') : IsoA (r.payD (c.left.obj x)) (r.payA s (c.reader.obj x')) :=
  (r.tallyD x).iso (r.tallyA v s h)

lemma receiptD (v : a.Vitrified)
    (hx : Valuable a.old.st a.old.head x) (hy : Valuable a.old.st a.old.head y)
    {f u} (hf : a.dLease x y f) (w : c.Spindle f u) :
    (r.tallyD x).Shows (r.tallyD y) (c.roll u) (r.payD.map (c.left.map x y f)) :=
  Voucher.shows_native _ (w.leased v hx hy hf)

variable (hx : c.Sold x x') (hy : c.Sold y y')
variable (hz : c.Sold z z') (ht : c.Sold t t')

lemma receiptA {g u} (hg : c.aLease x' y' g)
    (w : c.SpindleA (g.resized (c.parrot x.box) (c.parrot y.box)) u) :
    (r.tallyA v s hx).Shows (r.tallyA v s hy) (c.roll u) ((r.payA s).map (c.reader.map x' y' g)) :=
  r.shows (sends_chick s hx hy w hg)

lemma check_natural {f g} (hf : a.dLease x y f) (hg : c.aLease x' y' g)
    (e : c.passer.Matched f g) :
    r.payD.map (c.left.map x y f) ≫ₐ (r.check v s hy).hom =
      (r.check v s hx).hom ≫ₐ (r.payA s).map (c.reader.map x' y' g) := by
  obtain ⟨u,w,hu,hw,k⟩ := matched_wheels (e.resized (plump hx.wrapped) (plump hy.wrapped))
  have d := r.receiptD v.toVitrified hx.left.toValuable hy.left.toValuable hf hu
  have b := r.receiptA v s hx hy hg hw
  exact d.natural b (k.charge v.toVitrified v.toCeramic hy.left.toValuable _)

lemma check_mixed {f g h k}
    (hf : a.dLease x y f) (hg : c.aLease y' t' g)
    (hh : c.aLease x' z' h) (hk : a.dLease z t k)
    (e : c.passer.Cleared f g h k) :
    r.payD.map (c.left.map x y f) ≫ₐ (r.check v s hy).hom ≫ₐ
        (r.payA s).map (c.reader.map y' t' g) =
      (r.check v s hx).hom ≫ₐ (r.payA s).map (c.reader.map x' z' h) ≫ₐ
        (r.check v s hz).inv ≫ₐ r.payD.map (c.left.map z t k) ≫ₐ
        (r.check v s ht).hom := by
  obtain ⟨_,_,_,_,i,j,k,l,m⟩ := cleared_wheels (e.resized (plump hx.wrapped)
    (plump hy.wrapped) (plump hz.wrapped) (plump ht.wrapped))
  have d := r.receiptD v.toVitrified hx.left.toValuable hy.left.toValuable hf i
  have d' := r.receiptD v.toVitrified hz.left.toValuable ht.left.toValuable hk l
  have b := r.receiptA v s hy ht hg j
  have b' := r.receiptA v s hx hz hh k
  exact d.mixed b b' d' (m.charge v.toVitrified v.toCeramic ht.left.toValuable _)

end Route

def counterD (m : I → Marker) (d : Cart.Allow a.engine D) : Cart.Desk a.engine D ι :=
  ⟨a.old.st, a.old.head, c.left, m, d⟩

def counterA (n : (Σ _ : I, x.cabin.J) → Marker) (e : Cart.Allow c.engine D) : Cart.Desk c.engine D ι :=
  ⟨c.edict.st, c.edict.head, c.reader, n, e⟩

def admitD (m : I → Marker) (d : Cart.Allow a.engine D) : Prop :=
  ∀ {x y f}, (c.counterD m d).On x → (c.counterD m d).On y → d x y f → a.dLease x y f

def admitA (n : (Σ _ : I, x.cabin.J) → Marker) (e : Cart.Allow c.engine D) : Prop :=
  ∀ {x y f}, (c.counterA n e).On x → (c.counterA n e).On y → e x y f → c.aLease x y f

namespace Route

variable {c} (r : c.Route) (v : a.Porcelain) (s : c.Shop)
variable {μ : I → Marker} {ν : (Σ _ : I, x.cabin.J) → Marker}
variable {d : Cart.Allow a.engine D} {e : Cart.Allow c.engine D}

include v in
lemma sell {p q} (h : Cart.Joint c.passer (c.counterD μ d) (c.counterA ν e) p q) :
    c.Sold p q :=
  sold v.toVitrified h.pair ⟨⟨_,h.left.marked⟩,h.left.live⟩
    ⟨⟨_,h.right.marked⟩,h.right.live⟩

def post (hd : c.admitD μ d) (he : c.admitA ν e) :
    Cart.Post c.passer (c.counterD μ d) (c.counterA ν e) where
  H := Coat.atrium r.C
  L := r.fareD.carriage
  R := (r.fareA s).carriage
  iso h := (Coat.foyer r.C).liftIso (r.check v s (sell v h))
  natural p q _ _ hf hg mat := by
    have z := r.check_natural v s (sell v p) (sell v q)
      (hd p.left q.left hf) (he p.right q.right hg) mat
    exact z
  mixed p q t u _ _ _ _ hf hg hh hk mat := by
    have z := r.check_mixed v s (sell v p) (sell v q) (sell v t) (sell v u)
      (hd p.left q.left hf) (he q.right u.right hg)
      (he p.right t.right hh) (hd t.left u.left hk) mat
    exact z

lemma post_level (hd : c.admitD μ d) (he : c.admitA ν e) :
    (r.post v s hd he).Level :=
  ⟨r.fareD.scales, (r.fareA s).scales⟩

include r v in
lemma post_exists (hd : c.admitD μ d) (he : c.admitA ν e) :
    ∃ P : Cart.Post c.passer (c.counterD μ d) (c.counterA ν e), P.Level := by
  obtain ⟨store⟩ := v.retail c
  exact ⟨_,r.post_level v store hd he⟩

end Route
end Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
