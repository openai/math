module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Receiver
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Echoes

/-!
Audit of active signals, over a year of angular refinements.

* Preservation of distances on legacy, uniformly across allowed
  readings.
* For each larger-source cut, the readout also agrees asymptotically
  with the readout of its tip.
* At endpoint readings, legacy signals additionally have a prescribed
  reply identified in the actual cloud. (This is used to synchronize
  with actual end movements.)

Critical regime: allow legacy cuts to vary arbitrarily per month, thus
handling a whole older step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open scoped Ac
open LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes} {d : Place.Actual B p} {t : Timbral d}
variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {G : WireSys B.N} {A : Stock B.N.op S}

variable (r : Receiver t M) (g : Console M.op G.op A)
variable {I Θ : Type} (U : UFrame I)
variable (n : I → Mark p) (f : ∀ i, Hatch t G (n i).a)
variable (age : I → Θ)
variable {L : WireSys B.N.op} (inc : L.Emb A.sys)

/-- Active land replies. -/
structure Response (d : Place.Actual B p) (P : WireSys B.N.op) (N : Mark p) where
  get {X} : P.pred X → (land d N).pred X

variable (tip : A.sys.Spec A.sys) (s : ∀ i, Response d A.sys (n i))

def lossAt (N : Mark p) (F : Hatch t G N.a)
    (b : Look t.slots N) {X} (x y : A.sys.pred X) :=
  dist x y - dist ((r.showAt g N F b).sp x) ((r.showAt g N F b).sp y)

structure Audit : Prop where
  loss (b : ∀ i, Look t.slots (n i)) {X} (x y : Θ → L.pred X) :
    Tendsto (fun i => lossAt r g _ (f i) (b i) (inc (x (age i))) (inc (y (age i))))
      U.f (𝓝 0)
  requote (b : ∀ i, Look t.slots (n i)) {X} (x : A.sys.pred X) :
    Tendsto (fun i => dist ((r.showAt g _ (f i) (b i)).sp x)
      ((r.showAt g _ (f i) (b i)).sp (tip.sp x))) U.f (𝓝 0)
  atEnd (b : ∀ i, Look t.slots (n i)) (he : ∀ i, (b i).End)
    {X} (x : Θ → L.pred X) :
    Tendsto (fun i => dist
      ((r.showAt g _ (f i) (b i)).sp (inc (x (age i))))
      (fill r.valid _ _ (b i).arm ((s i).get (inc (x (age i)))))) U.f (𝓝 0)

variable {r g U n f age inc tip s}

theorem Audit.pull {I' : Type} {U' : UFrame I'} {e : I' → I}
    (h : Audit r g U n f age inc tip s) (he : Tendsto e U'.f U.f) :
    Audit r g U' (n ∘ e) (fun j => f (e j)) (age ∘ e) inc tip (fun j => s (e j)) where
  loss b _ x y :=
    uniform_comp (f := fun i z =>
        lossAt r g _ (f i) z (inc (x (age i))) (inc (y (age i))))
      (fun c => h.loss c x y) he b
  requote b _ x :=
    uniform_comp (f := fun i z =>
        dist ((r.showAt g _ (f i) z).sp x) ((r.showAt g _ (f i) z).sp (tip.sp x)))
      (fun c => h.requote c x) he b
  atEnd b hb _ x :=
    uniform_comp (f := fun i (z : {b : Look t.slots (n i) // b.End}) =>
        let p := inc (x (age i))
        dist ((r.showAt g _ (f i) z.val).sp p)
          (fill r.valid _ _ z.val.arm ((s i).get p)))
      (fun c => h.atEnd _ (fun i => (c i).property) x) he (fun j => ⟨b j,hb j⟩)

def response {N} (k : Seal G A (r.table N)) : Response d A.sys N where
  get {X} := r.reply (X := X.unop) N k

private theorem hot_loss {N : Mark p} {F : Hatch t G N.a} (b) {X : B.N}
    (x y : A.sys.pred X.op) :
    lossAt r g N F b x y = ((r.menu g N F).test b).loss x y :=
  congrArg (dist x y - ·) (r.dist_showAt g N F b x y)

theorem audit_of_echoes
    {k : ∀ i, Seal G A (r.table (n i))}
    (he : Echoes U age inc k (fun i => r.menu g _ (f i)))
    {q : G.Spec G}
    (hq : QuoteOK U (fun i => r.menu g _ (f i)) q)
    (map : ∀ j {X : B.N} (x : G.pred (M.bat j ⊗ₒ X)),
      tip.sp (shut g j x) = shut g j (q.sp x)) :
    Audit r g U n f age inc tip (fun i => response (k i)) where
  loss b X x y :=
    (he.loss (X := X.unop) b x y).congr
      fun i => (hot_loss (X := X.unop) (b i) _ _).symm
  requote b X x :=
    (hq.hot (X := X.unop) tip map b x).congr
      fun i => (r.dist_showAt (X := X.unop) g _ (f i) (b i) x _).symm
  atEnd b hb X x :=
    (he.ep (X := X.unop) b hb x).congr
      fun i => (r.dist_reply (X := X.unop) g _ (f i) (b i) (k i) _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
