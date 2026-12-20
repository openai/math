module

public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.BeamService
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam.Dual
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetSpec
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Spec

/-!
# Beam service

Use the unary cost bound to choose the threshold, Duo to transport the dual
cone in width, exact specialization via the paired cone theorem. Locally
the single frame calculation gives the profile.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare.BeamAux

open Sheet Cones C14 Translation

variable {W : Coh} {E : Curve}

section
variable (l : Loom W E.dyadic) (j : ℕ)

/-- Vertical packets from loom; as in Bank.packets. -/
def pk (Ps : GoodSet) (p q : Nat.Primes) : Packets W 1 E where
  D := ⟨l.R, Ps, p, q⟩
  pkt B w i g x := (W.η.ob (l.R.S B w)).perp (l.packY (y i) B w g x)

/-- Horizontal packets at normalized depth. -/
def wing (b : ℝ) : Wing W E.dyadic where
  obj := l.Z
  pkt g t := (W.η.ob l.Z).perp (l.packZ j g (t*b))

/-- Horizontal rectangles on the unary pair. -/
def hz : Duo.Hz W 1 E.dyadic where
  E := l.Z
  rect g x := fmeet (W.H l.Z).full Finset.univ
    fun i => (W.η.ob l.Z).perp (l.packZ j (g i) (x i))

abbrev vert : ℕ := y (0 : Fin 1)

abbrev test (b e : ℝ) : Test := ⟨{vert}, price b e⟩

def primal (B : Box) (b e w : ℝ) :=
  (l.net B w).cone B (.one vert j) (test b e)

def cut (B : Box) (b e : ℝ) : Drum.Strip W :=
  fun w => (W.η.ob (l.obj B w)).perp (primal l j B b e w)

structure Setup [W.Zonal] (Ps : GoodSet) (p q : Nat.Primes)
    (sh : Shape) (B : Box) (b : ℝ) : Prop extends Narrow B b where
  good : (pk l Ps p q).Good 1
  reg : W.Register l.Z
  vle (i : Fin 1) (B w g t) : l.packY (y i) B w g t ≤ (W.η.ob (l.R.S B w)).full
  hle (g t) : l.packZ j g t ≤ (W.η.ob l.Z).full
  a : sh.a vert = 1
  c : sh.c j = b
  law : l.Law Ps sh (.one vert j)

end

namespace Setup

variable [W.Zonal] {l : Loom W E.dyadic} {j : ℕ} {Ps : GoodSet} {p q : Nat.Primes}
  {sh : Shape} {B : Box} {b e : ℝ}
  (h : Setup l j Ps p q sh B b)

include h

theorem bundle_S (w : ℝ) : W.Bundle (l.R.S B w) :=
  h.good.drum.rf.bundle_S B w

theorem bundle (w : ℝ) : W.Bundle (l.obj B w) :=
  (h.bundle_S w).mul h.reg.bundle

theorem valid : (test b e).Valid B ((Pairing.one vert j : Pairing E.dyadic).s) :=
  ⟨Finset.Subset.refl _, h.toNarrow.valid⟩

theorem primal_le (w : ℝ) : primal l j B b e w ≤ (W.η.ob (l.obj B w)).full :=
  ((h.law.generic B w).cone_mem le_rfl h.valid.sub).2

theorem link : Duo.Link (pk l Ps p q).vert (hz l j) l y (fun _ => j) where
  rf := rfl
  hz := rfl
  y_inj := y_injective
  z_inj := fun _ _ _ => Subsingleton.elim ..
  horiz := ⟨fun _ => h.hle, fun _ _ => rfl⟩
  vert A w := ⟨fun i => h.vle i A w, fun _ _ => rfl⟩

theorem hz_good : (hz l j).Good :=
  ⟨h.reg, fun _ _ => by dsimp only [hz]; exact fmeet_le_self ..⟩

theorem cut_eq [Duo.API] (w : ℝ) :
    cut l j B b e w = Duo.cone (pk l Ps p q).vert (hz l j) 0 e (2*b) B w :=
  Duo.API.cone h.good.vert h.hz_good h.link B w (.one vert j) {vert}
    Y_one.symm (fun _ => rfl) 0 (fun _ g => (add_zero g).symm) e (2*b)

theorem rad [Duo.API] {u w : ℝ} (le : u ≤ w) :
    (((pk l Ps p q).D.extend l.Z).del p B w u).map (cut l j B b e w) = cut l j B b e u := by
  rw [h.cut_eq, h.cut_eq]
  exact (Duo.API.sheetwise h.good.vert h.hz_good 0 e (2*b)).p B le

variable {r : Nat.Primes} {d : ℝ}

theorem focus (w : ℝ) (hr : r ∈ Ps) (hd : 0 ≤ d) :
    Focus ((l.locNet B w r d).frame (.one vert j) vert) B W.charge (d*l.mult) b := by
  have law := h.law.loc B w hr hd
  refine ⟨h.toNarrow, ?_, ?_⟩
  · rw [← h.a, ← h.c]
    exact law.regular (Finset.mem_singleton_self vert)
  · rw [← h.a, ← h.c]
    exact law.single (Finset.mem_singleton_self vert)

variable [BackAPI]

omit h in
theorem bar_perp {A : W.C.Ob} {X : W.G.Cut} (hx : X ≤ (W.η.ob A).full) :
    (W.place r).bar d A ((W.η.ob A).perp X) =
      ((W.place r).red d A).perp ((W.place r).spec d A X) := by
  rw [Coh.Place.bar, Ob.orth_perp hx]

theorem matched (w : ℝ) (r : Nat.Primes) (hd : 0 ≤ d) :
    Match (((pk l Ps p q).wing B w).bar (W.place r) d)
      ((wing l j b).bar (W.place r) d)
      ((W.place r).red d (l.obj B w)) b
      ((l.locNet B w r d).frame (.one vert j) vert) := by
  let A := l.R.S B w
  let Z := l.Z
  let v := W.place r
  refine ⟨rfl, rfl, ?_, ?_, ?_, fun _ _ => Ob.perp_le .., fun _ _ => Ob.perp_le ..⟩
  · change ((v.red d A).back * (v.red d Z).back).full = (v.red d (A*Z)).back.full
    rw [← Ob.back_mul, v.red_mul_red]
  · funext g t
    let X := l.packY vert B w g t
    have hx : X ≤ (W.η.ob A).full := h.vle 0 _ _ _ _
    have dom : v.Dom A X := (W.extended r).dom ⟨h.bundle_S w, hx⟩
    change v.bar d A ((W.η.ob A).perp X) ⊛ (v.red d Z).back.full =
      (v.red d (A*Z)).perp (v.spec d (A*Z) (X * (W.η.ob Z).full))
    rw [bar_perp hx, dom.spec_mul_red_full hd h.reg.bundle, ← v.red_mul_red]
    exact (Ob.perp_mul_full (dom.spec_le hd) _).symm
  · funext g t
    let X := l.packZ j g (t*b)
    have hx : X ≤ (W.η.ob Z).full := h.hle ..
    have dom : v.Dom Z X := (W.extended r).dom ⟨h.reg.bundle, hx⟩
    change (v.red d A).back.full ⊛ v.bar d Z ((W.η.ob Z).perp X) =
      (v.red d (A*Z)).perp (v.spec d (A*Z) ((W.η.ob A).full * X))
    rw [bar_perp hx, dom.spec_red_full_mul hd (h.bundle_S w), ← v.red_mul_red]
    exact (Ob.perp_full_mul _ (dom.spec_le hd)).symm

variable [PairedThm.{0,1}]

theorem bar_cut (w : ℝ) (hr : r ∈ Ps) (hd : 0 ≤ d) :
    (W.place r).bar d (l.obj B w) (cut l j B b e w) =
      ((W.place r).red d (l.obj B w)).perp
        (((l.locNet B w r d).frame (.one vert j) vert).cone (price b e) B) := by
  rw [cut, bar_perp (h.primal_le w), ← Net.cone_singleton _ _ _ h.toNarrow.valid]
  apply congrArg
  have sc := Coh.monoScaleOn_spec r hd (h.bundle w)
  exact (h.law.generic B w).spec_cone (h.law.loc B w hr hd)
    ⟨⟨sc.lo, sc.hi, fun _ _ => rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ sc h.valid

theorem profile (he : Range b e) (w : ℝ) (hr : r ∈ Ps) (hd : 0 ≤ d) :
    Profile (((pk l Ps p q).wing B w).bar (W.place r) d)
      ((wing l j b).bar (W.place r) d)
      ((W.place r).bar d (l.obj B w) (cut l j B b e w)) := by
  rw [h.bar_cut w hr hd]
  exact (h.matched w r hd).profile (h.focus w hr hd) he

theorem beam [Duo.API] (he : Range b e) {C : ℝ}
    (cost : CostLE (l.obj B B.mass) (primal l j B b e B.mass) C) :
    Nonempty (Beam (pk l Ps p q) B (wing l j b) C) := by
  have cut_le (w : ℝ) : cut l j B b e w ≤ (W.H (l.obj B w)).full := Ob.perp_le ..
  refine ⟨⟨cut l j B b e, cut_le, fun le => h.rad le, ?_, ?_,
    fun w _ hr _ hd => h.profile he w hr hd.le⟩⟩
  · change W.Regular (l.obj B B.mass) _
    refine ⟨⟨h.bundle _, cut_le _⟩, ?_⟩
    rw [cut, Ob.orth_perp (h.primal_le _)]
    exact cost.reg
  · change W.cost (l.obj B B.mass) _ ≤ _
    rw [Coh.cost, cut, Ob.orth_perp (h.primal_le _)]
    exact cost.le

end Setup

open Mix

public theorem beamService [BackAPI] [Duo.API] [PairedThm.{0,1}] :
    BeamService := by
  constructor
  intro T W inst a M Ps p q k C c i x b B output good lane pos reg thin
  let posts : Fin 1 → Post a := fun _ => x
  let centers : Fin 1 → ℚ := fun _ => c
  let l := k.loom M posts centers b
  have fr : frames posts = x.fr := by simp [frames, posts]
  have ray : rays posts centers b = b • x.ray c := by simp [rays, posts, centers]
  have lz : l.Z = M.host c x b := by
    change M.obj (frames posts) (rays posts centers b) = _
    rw [fr, ray]
  have hw : wing l x.z b = M.wing c x b := by
    dsimp only [wing, l, Bank.loom]
    rw [fr, ray]
    rfl
  have joint : Joint M Ps C l posts 1 b :=
    output.joint ((postsOK_one posts i).mpr lane) pos
  have pairing : (Pairing.same (Y 1) (mate posts) : Pairing T.E.dyadic) = .one vert x.z := by
    rw [Y_one, mate_one]
  have setup : Setup l x.z Ps p q (shape posts 1 b) B b := by
    refine ⟨⟨thin.lo, thin.hi, thin.le.trans thin.ell⟩, good, lz.symm ▸ reg,
      ?_, ?_, ?_, rfl, ?_⟩
    · intro u A w g t
      exact (output.represents p q A w).le u g t
    · intro g t
      exact M.packet_le ..
    · exact Rat.cast_one
    · rw [← pairing]
      exact joint.law_same
  obtain ⟨e, he, cost⟩ := joint.unary rfl rfl thin.pos thin.le thin.lo
  rw [pairing, Y_one] at cost
  rw [← hw]
  exact setup.beam he cost

end OAI.NumberTheory.BSD.RADCOM.Compare.BeamAux
