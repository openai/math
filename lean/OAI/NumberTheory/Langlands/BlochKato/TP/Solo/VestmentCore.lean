module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Vestment
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Mail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.AmberLaw.AmberAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.RegenAPI.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.WalletAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.SheerStarAPI.StarAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.BeaconSharpAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Flash
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CatalystCore
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.CordSplit
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Offers
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Carousel.Voyage
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Response

/-!
# Produce the Solo ticket
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open ArithmeticGeometry.Langlands

open Function Studio Studio.Fabric Studio.Fabric.Op CX Scale Armor Crown

set_option autoImplicit false

/- Same pattern as Jewel for the production/regen/first-catalyst combination.
   Here the wind's on a different size, so we trim the ticket. -/

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {p : ℕ} [Fact p.Prime] {R : Rates K}

variable {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}
  {A : Aura K} {e : Court A.S} {S : Finset CMP.VPlace}

section
omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private theorem broad_sound {J : Type} [Fintype J] [DecidableEq J] (tr : Routes c S)
    {r : Rotor K p J} (s : r.Sound) (ur : ∀ q ∉ c.bad, r.Unram (Wind.place q)) :
    Armor.Sound r.P S := by
  refine ⟨s.P_one, s.P_mul, s.P_continuous, fun v hv => ?_⟩
  obtain ⟨_, rfl⟩ := FinPlace.ratEquiv.symm.surjective v
  exact ur _ (tr.not_bad hv)

omit [GalCompact K] [Stabilizers K] [Fintype d]

open ENV.Shader in
private theorem broad_factor {J : Type} (c : Cargo K p Δ ι d) (r : Rotor K p J) g i j :
    r.P g i j = (Routes.tate c).P g⁻¹ ((), ()) ((), ()) * (r.twist c.n).P g i j := by
  rw [Routes.tate_square, square_apply, map_inv, zpow_natCast, inv_pow]
  let t := cyclo ℚ p g ^ c.n
  change _ = (↑(t⁻¹) : ℤ_[p]) * (↑t * r.P g i j)
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end

variable [ArtinContact K] [PaletteAPI K] [ForestTheorem] [HitchAPI K]
variable [MailLaw] [WalletAPI K] [StellarAPI K] [SheerStarAPI K] [BeaconSharpAPI K]

private theorem request (receipt : Pixel.ReceiptAPI K) (glyph : Pixel.GlyphAPI K)
    (regen : Regen.RegenAPI K) (amber : AmberLaw)
    (ad : Advent c) (z : Crown.Zenith R c.χ A e) (tr : Routes c S)
    (a : Axes A.b) (f : Orb z.sound c.q S) :
    Request c a f := by
  obtain ⟨J,_,_,_,r,W,η,π,graft,sound,_,awake,less,ur,blow⟩ := ad
  let gx := f.fleet.game r c.n
  let active := fun i => i ∈ a.J
  let X := z.sound.sky f.I
  let P := A.reef p f.I
  let dock := z.sound.dock p f.I
  have nat := z.sound.nation p f.I
  let wt : Wind Unit := Wind.tate c.n
  have breeze : Breeze S W :=
    fun _ q => blow.fair _ (tr.not_bad q)
  have gentle : Breeze S wt :=
    fun _ q => tr.tate_blow.fair _ (tr.not_bad q)
  have x : gx.Right S X.spin W wt :=
    f.works.right sound less
      (fun _ q => blow.xAt _ (tr.not_bad q))
      (fun _ q => tr.tate_blow.xAt _ (tr.not_bad q))
  obtain ⟨gp,p2,mailedR,mailedV,calm⟩ := MailLaw.armoryPlus receipt e.ready A.T f.I tr.safe
    (W := W) (W' := wt) (V := r) (broad_factor c r)
    (broad_sound tr (sound.twist _) blow.unram) tr.tate_sound
    (broad_sound tr sound ur)
    (fun _ q => blow.pAt _ (tr.not_bad q))
    (fun _ q => tr.tate_blow.pAt _ (tr.not_bad q))
  have recoil : Regen.Recoil A.quay S f.π dock gp gx := by
    obtain ⟨g,m,bal,chord⟩ := z.bells
    refine regen z.sound.toShines z.sound.toBindery bal e.L chord f.I.alloySize f.many
      breeze p2.right x ?_
    intro _ u ok
    exact ⟨p2.calm (ok.light_inks f.I Cart.empty),
      MUL.Fleet.Calm.game (f.calm _ (f.polished.inter u ok)) sound less c.n⟩
  have sing : Singing A.quay S dock gp.r gx.r W :=
    ⟨nat,breeze,p2.right.league_r.stirs,x.league_r.stirs,
      p2.right.turns_r.toTraverses,x.turns_r.toTraverses⟩
  have launch : CX.Launch A.quay S f.π dock gp.r gx.r W :=
    sing.launch A.panel_ok tr.safe.arch f.long x.league_r.glides glyph
      (WalletAPI.valid z.sound.toShines f.I.alloySize)
      f.polished.pays f.polished.copper f.guides
      (sound.twist _) blow.lesser ((Rotor.awake_twist_iff ..).mpr awake)
  obtain ⟨_,sharp,pass⟩ := BeaconSharpAPI.sharpTicket (active := active)
    A.panel_ok nat p2.right x gentle launch.mast recoil
    tr.safe.arch f.long a.ne a.hu a.hz

  -- Cords of the graft.
  let χ := MUL.coefSteady (z.sound.coef f.I)
  let ψ := A.amber p f.I
  let u := η.map χ
  let q := π.map ψ
  have ink : ConstantInk (S := A.S) (I := f.I) (p := p) (T := A.T) ψ := A.amber_inks p f.I
  have su : Steady X u := ⟨fun j l =>
    (z.sound.row f.I).coef_const_stirs (z.sound.stir f.I) (η j l) _⟩
  have sq : Steady P q := ⟨fun j l => A.amber_stirs p f.I (π j l) _⟩
  have cu : Clear u S gx.t := fun j l =>
    (MUL.Fleet.Calm.game (f.works.calm (Aqp.const f.I (η j l))) sound less c.n).calm_t
  have cq : Clear q S gp.t := fun j l =>
    (calm ink (π j l)).calm_t
  have cross : Cross dock A.quay.Use u q := amber K R A z.sound p f.I graft.mink
  have firm : Firm u := fun h => firm_split χ graft.x_left h
  -- Both effective and original sets of rolls.
  obtain ⟨rp,_,_,b⟩ := mailedR tr.effective_sound
  have rp' : rp.Braid gp.r (Envoy S) (ml Δ q) := b ink π (graft.twist c.n).P_full
  obtain ⟨vp,archive,_,b⟩ := mailedV tr.sound
  have vp' : vp.Braid gp.v (Envoy S) (ml Δ q) := b ink π graft.P_full
  have rx' : gx.r.Braid (f.fleet.roll c.effective) (Envoy S) (ml Δ u) := by
    unfold u
    rw [← map_kronecker]
    exact f.works.intertwine (sound.twist _) blow.lesser
      (tr.legal.sound.twist _) ((Rotor.lesser_twist_iff ..).mpr tr.legal.lesser)
      (graft.twist c.n).X_full
  have vx' : gx.v.Braid (f.fleet.roll c.R) (Envoy S) (ml Δ u) := by
    unfold u
    rw [← map_kronecker]
    exact f.works.intertwine sound less tr.legal.sound tr.legal.lesser graft.X_full

  have mast : SheerMast A.quay S f.π dock gp.r gx.r (ml Δ u) (ml Δ q) :=
    launchSheer launch su sq @firm rp' rx' cross
  have ticket := trimmed (K := K) (I := f.I) (S := S)
    (P := P) (X := X) (p := A.quay) (m := dock)
    (D := Δ) (ι := J) (L := Δ × ι)
    (y := a.u) (gp := gp) (gx := gx) (active := active) (vp := vp) (vx := f.fleet.roll c.R)
    (u := ml Δ u) (q := ml Δ q)
    sharp pass nat.xUse a.hz (su.ml Δ) (sq.ml Δ) (cu.ml Δ) (cq.ml Δ) vp' vx' mast
  refine Request.inlet z tr a f archive p2.archive_t p2.right.league_t.glides x.league_t.glides ?_
  exact Carousel.voyage ticket

theorem vestment_core [supply : Arc.OpenSupplyAPI]
    (receipt : Pixel.ReceiptAPI K) (glyph : Pixel.GlyphAPI K)
    (regen : Regen.RegenAPI K) (amber : AmberLaw) : Vestment R := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ad
  constructor
  intro _ _ z _ tr a f d₀
  exact (request receipt glyph regen amber ad z tr a f).offer d₀

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
