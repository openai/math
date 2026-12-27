module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACStock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Dimensioned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Rig


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

open SAC CategoryTheory Limits Opposite

/-- Δ as reduced sheaves; labels. -/
structure Alphabet (P : Plaza) where
  S : TestSite
  /-- Δ equivalent to the full subcategory of reduced sheaves. -/
  F : P.Δ ⥤ S.Sh
  full : F.Full
  faithful : F.Faithful
  reduced (Y) : S.Reduced (F.obj Y)
  onto (G) : S.Reduced G → ∃ Y, Nonempty (F.obj Y ≅ G)
  lim : PreservesLimits F
  colim : PreservesColimits F

  entropy_zero (Y) : S.entropy (F.obj Y) = 0 ↔ IsZero Y
  entropy_iso {Y Z} (e : Y ≅ Z) : S.entropy (F.obj Y) = S.entropy (F.obj Z)
  entropy_exact (E : ShortComplex P.Δ) (h : E.ShortExact) :
    S.entropy (F.obj E.X₂) = S.entropy (F.obj E.X₁) + S.entropy (F.obj E.X₃)

  /-- Quiet field. -/
  q : S.Signal
  /-- Label classes modulo quiet, sheafified. -/
  ambient : Ab ⥤ P.Δ
  cls (M : Ab) {U} : S.L U M →+ (F.obj (ambient.obj M)).obj.obj (op U)
  kernel (M : Ab) {U} (x : S.L U M) : cls M x = 0 ↔ q.read x
  coeff {M N : Ab} (g : M ⟶ N) {U} (x : S.L U M) :
    (F.map (ambient.map g)).hom.app (op U) (cls M x) = cls N (x.map g)
  pull (M : Ab) {U V} (a : V ⟶ U) (x : S.L U M) :
    (F.obj (ambient.obj M)).obj.map a.op (cls M x) = cls M (S.pull a x)
  locally (M) {U} (y : (F.obj (ambient.obj M)).obj.obj (op U)) :
    ∃ s ∈ S.J U, ∀ V (a : V ⟶ U), s a →
      ∃ x, cls M x = (F.obj (ambient.obj M)).obj.map a.op y

  /-- For p above q, the subsheaf of classes from p-readable labels. -/
  group (p : S.Signal) (M : Ab) : Subobject (ambient.obj M)

  readable (p : S.Signal) (hp : q ≤ p) (M : Ab) {U} (x : S.L U M) :
    p.read x ↔ ∃ y, (F.map (group p M).arrow).hom.app (op U) y = cls M x
  entropy_group (p : S.Signal) (hp : q ≤ p) (M : Ab) :
    S.entropy (F.obj (group p M)) = p.info q M
  meet {p p' r : S.Signal} (hp : q ≤ p) (hp' : q ≤ p') (h : p.Intersect p' r)
      (M : Ab) :
    group r M = group p M ⊓ group p' M

attribute [local instance 2000] Preorder.smallCategory

/-- Calibration.

Test the map `field` on sensors: these include top and bottom and are
closed under meets and push, see `SensorClosure`. -/
structure Scope {w} (A : Stock w) (P : Plaza) (b : ℝ) extends Alphabet P where
  dimensioned : S.Dimensioned
  field (I : Finset ℝ) (d : I → Pole) : Subobject (rectangle A.W d) → S.Signal
  quiet (I d u) : q ≤ field I d u
  mono (I d) {u v} : u ≤ v → field I d u ≤ field I d v
  bot (I d) : field I d ⊥ = q
  inf (I d) {u v} : Sensor A.jets d u → Sensor A.jets d v →
    (field I d u).Intersect (field I d v) (field I d (u ⊓ v))
  calibration (I d) {u} : Sensor A.jets d u →
    ∀ (Z : Type) [Finite Z] [Nonempty Z],
      (field I d u).info q Z =
        ENNReal.ofReal (size u / b ^ I.card * Real.log (Nat.card Z))

  push (I : Finset ℝ) {d e} (h : d ≤ e) {u} : Sensor A.jets d u →
    field I e (imageSubobject (u.arrow ≫ transition A.W h)) = field I d u
  enlarge {I J : Finset ℝ} (h : I ⊆ J) (e : J → Pole) (he : ∀ j : J, j.val ∉ I → e j = b • H) :
    field I (fun i => e ⟨i.val, h i.property⟩) ⊤ = field J e ⊤
  enlarge_jet {I J : Finset ℝ} (h : I ⊆ J) (e : J → Pole)
      (he : ∀ j : J, j.val ∉ I → e j = b • H)
      (i : I) (s : Slot) (x : s.P.Point) (t : ℝ) :
    let ι (a : I) : J := ⟨a.val, h a.property⟩
    let d := e ∘ ι
    field I d (cylinder A.jets d (i, .inr ⟨s,x⟩) t) =
      field J e (cylinder A.jets e (ι i, .inr ⟨s,x⟩) t)

/-- Wiring on a positive rectangle consists of label classes in the field
for whole sections. -/
structure Scope.Certifies {w} {A : Stock w} {P : Plaza} {b}
    (L : Scope A P b) {I : Finset ℝ} (R : Rig P w I) : Prop where
  wiring :
    ∃ j : ∀ d, R.W d ⟶ L.ambient,
      (∀ d M, Mono ((j d).app M) ∧
        imageSubobject ((j d).app M) = L.group (L.field I d.val ⊤) M) ∧
      ∀ d e (h : d ≤ e), R.inc h ≫ j e = j d
  mono {d e} (h : d ≤ e) (M) : Mono ((R.inc h).app M)
  entropy (d) (M : Ab) [Finite M] :
    L.S.entropy (L.F.obj ((R.W d).obj M)) =
      ENNReal.ofReal ((∏ i, (w.width (d.val i) / b)) * Real.log (Nat.card M))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
