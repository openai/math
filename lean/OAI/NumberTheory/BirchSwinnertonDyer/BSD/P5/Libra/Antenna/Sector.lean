module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.Spent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchWeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Coat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Skiff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpMatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Parcel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Perform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 P4 P4.WX P4.Bead

namespace Antenna

variable {C : Context} {W : WX C} (u : Antenna W)

section
/-! ## The same screen in a single-index window -/

open P3.Raw Cabin Pin Rect
variable (φ : LocallyConstant ArchSector ℤ) (i : W.α)

local notation "∞" => Place.infinite ratInf

section

abbrev booth : Cabin C :=
  { I := W.I, ne := ⟨u.x⟩, B := W.B i, allows := W.allows i }

public abbrev spokes : Spokes := .single (W.k i u.x)

lemma visit : (u.booth i).Covers (.base C) (u.spokes i) := by
  have part : (↑(u.spokes i).face : Set ℝ) ⊆ (u.booth i).range := by
    simp [spokes, P3.Stars.Aster.single]
  exact ⟨(u.booth i).room_base, part, part.trans (u.booth i).block.subset,
    fun _ => .const _⟩

variable (p : Nat.Primes)

/-- Album on which we want to see the screen. -/
abbrev album :=
  (u.visit i).albumB 1 p ∞ 0 (u.k i)

abbrev site := (u.booth i).axis (u.spokes i).root
abbrev size := (u.booth i).W.span
  ((u.booth i).dp0 (u.k i) - (u.booth i).dp0 0)
abbrev guard := Gate.arch (u.site i) (u.size i)
abbrev mark := ((u.booth i).W.zoneInk (u.site i) φ).op (u.size i)

end

variable (p : Nat.Primes)

private lemma cuts_of : (u.album i p).box.ps =
    (u.guard i).cuts (u.booth i).W.dial := by
  unfold guard size
  erw [(u.booth i).W.span_cuts]
  have e : (u.visit i).pose.nodes = [] := by simp [Cabin.Covers.pose,spokes,P3.Stars.Aster.single]
  have h : ((u.visit i).lays 1).box.ps = [] := by rw [Pose.Lays.box_ps,e,List.map_nil]
  exact congrArg (_ :: ·) h

private lemma works : (u.booth i).W.station.Works (u.guard i) 0 (u.mark φ i) :=
  ((u.booth i).W.good_zone ..).works _

private lemma mark_has : (u.booth i).W.station.Has (u.album i p).box.ps 0 (u.mark φ i) := by
  rw [cuts_of]
  exact (u.works φ i).has

private abbrev step : W.Step (u.booth i).W :=
  have : Finite (u.booth i).W.α := inferInstanceAs (Finite Unit)
  ⟨fun _ => i,.refl _,fun _ => .refl _,Budget.linLe_finite _ _⟩

private lemma agree : (u.step i).Matches u.ps (u.album i p).box.ps
    (u.ink φ) (u.mark φ i) := by
  have e : u.site i = u.x := (u.booth i).axis_k u.x
  rw [cuts_of, ← u.cuts]
  refine .of_works ((W.good_zone ..).works _) (u.works φ i) ?_ ?_
  · intro
    unfold guard
    rw [e]
    rfl
  · intros
    unfold mark
    rw [e]
    rfl

private lemma send_eq {V : WX C} (s : W.Step V) {j : V.α} (one : Subsingleton V.α)
    {x : W.Box} {y : V.Box} {D : Dress C}
    (v : x.Sees (s.r j) D) (w : y.Sees j D)
    {f : ∀ i, WOp (x.w i) (x.w i)} {g : ∀ i, WOp (y.w i) (y.w i)}
    (h : s.Matches x.ps y.ps f g)
    (a : W.station.Has x.ps 0 f) (b : V.station.Has y.ps 0 g) :
    v.send v ((Γmap (W.station.eval0 _ f)).app _) =
      w.send w ((Γmap (V.station.eval0 _ g)).app _) :=
  have m := s.matchBox_of_addr j one (v.addr.trans w.addr.symm)
  Box.SeesG.send_stepNat s v v w w m.toMatchTray m.toMatchTray m.d (h.natRel a b _ _)

/-- Raw action through the album. -/
private lemma screen_peer :
    (u.album i p).view.peer (u.album i p).view
      ((Γmap ((u.booth i).W.station.eval0 (u.album i p).box.ps (u.mark φ i))).app _) =
      (u.screen φ).raw i := by
  have l : W.station.Has u.ps 0 (u.ink φ) := by
    rw [← u.cuts]
    exact ((W.good_zone ..).works _).has
  have k := (u.visit i).cladB 1 p ∞ 0 (u.k i)
  unfold album
  rw [k.eq]
  refine Eq.symm (((u.capBand 1).send_raw (u.capBand 1) _ _).trans ?_)
  exact send_eq (u.step i) (j := ()) (inferInstanceAs (Subsingleton Unit))
    ((u.capBand 1).sees i) k.sees (u.agree φ i p) l (u.mark_has φ i p)

end

open TopologicalSpace P3.Raw Cabin Pin
local notation "∞" => Place.infinite ratInf

/-! ## Probe and play -/

private lemma performs {i : W.α} {p : Nat.Primes} (n : ℕ) {a : Beat W.I p} {X}
    (r : Album W i p a X) {f : ∀ i, WOp (r.box.w i) (r.box.w i)}
    (hf : W.station.Has r.box.ps 0 f) (op : WOp a.word a.word)
    (same : r.toRough r op = f i) {g : X ⟶ X}
    (peer : r.view.peer r.view ((Γmap (W.station.eval0 _ f)).app _) = g) :
    (r.tape n).Performs (r.tape n) op ((channel C p n).map g) := by
  let s := probe W i p n
  have fee : r.box.d + 0 ≤ r.box.d := (add_zero _).le
  refine r.performs_of_rough r n op ?_
  rw [same]
  refine Tape.performs_of_eval (hf.admits s) ((hf.rel s).fee fee) (r.says_tracks r peer ?_)
  exact WX.Box.tracks_Sat s r.solid r.solid (hf.rel s) fee

variable (φ : LocallyConstant ArchSector ℤ) (i : W.α)
variable (p : Nat.Primes) (n : ℕ)

private abbrev readout :=
  (channel C p n).map ((u.screen φ).raw i)

private lemma active :
    ((u.album i p).tape n).Performs ((u.album i p).tape n)
      (u.mark φ i ()) (u.readout φ i p n) :=
  performs n _ (u.mark_has φ i p) _ rfl (u.screen_peer φ i p)

private abbrev parcel : (u.booth i).Parcel p n (u.spokes i) ∞ (u.k i-0) 1 1 :=
  ((u.mark φ i ()).eval _ _).relax (by simp [mark])

private lemma spent :
    (u.visit i).Played (post (u.parcel φ i p n)) (u.readout φ i p n) :=
  (u.active φ i p n).says_eval

/-! ## Agreement by zones

Here we repeat the calculation of `P3.Raw.Cabin.Covers.hoop_unison`
using arch weights directly. -/

variable (U : Clopens ArchSector)

private abbrev zone : WZone (u.booth i).I :=
  .pin (u.site i) ∞ (part _ (ArchPiece.asPlace U) (u.k i - 0))

private lemma loc (g) (hg : (u.zone i U).Labels g) :
    ArchSector.ofRep (g (u.site i)) ∈ U :=
  ArchPiece.labels (u.size i) U () hg

private lemma wf : (u.zone i U).WFAt p :=
  ⟨(by intro h; cases h), (u.size i).atIndex (), part_le _ _ _⟩

private lemma res :
    ((u.booth i).radio p n).Restr ((u.zone i U).scuts p)
      ((u.booth i).soloNotes p (u.spokes i) ∞ (u.k i-0) (ArchPiece.asPlace U)) :=
  ((u.booth i).radio p n).restr (by
    rw [zone, site, WZone.scuts_pin, ← patch_ord]
    intro _ h
    obtain rfl := List.mem_singleton.mp h
    exact List.mem_cons_self)

private lemma shows :
    ((u.booth i).radio p n).Shows (u.zone i U).Fits
      (u.parcel φ i p n) ((u.mark φ i ()).testMat p n) := by
  have s : (u.mark φ i ()).Single (.pin (u.site i) ∞ ((u.size i).atIndex ())) :=
    ((u.booth i).W.good_zone ..).works _ |>.single _
  exact ((u.active φ i p n).admits.shows (s.fits
    (WZone.fits_of_le (WZone.Under.pin (part_le _ _ _))))).relax _

private lemma hue (d : ℕ) (e : ∀ x ∈ U, φ x = d) :
    Unison (ArchPiece.asPlace U) (post (u.parcel φ i p n)) (d • 𝟙 _) := by
  rw [← post_id, ← post_nsmul]
  apply post_unison
  have r := (u.booth i).restrict_patch p n (u.spokes i) ∞ (u.k i-0) (ArchPiece.asPlace U)
  have test := ((u.booth i).radio p n).accurate_zone (u.wf i p U) (u.res i p n U)
  refine test.eq ((u.shows φ i p n U).descend r)
    ((Sense.Shows.id.nsmul d).descend r) ?_
  intro g hg
  ext ⟨⟩ ⟨⟩
  simp [mark, Matrix.natCast_apply, WOp.testMat, e _ (u.loc i U g hg)]

public abbrev click := Covers.click (.base C) (u.spokes i) p n ∞ 0 (u.k i)

public abbrev shade :=
  (Sheet.base C).shade (u.spokes i) (flake p n) ∞ (ArchPiece.asPlace U) 0 (u.k i)

private lemma played_nat {b : Cabin C} {D z} (h : b.Covers D z)
    (v : Place ℚ) (k l : ℝ) (d : ℕ) :
    h.Played (p := p) (n := n) (v := v) (k := k) (l := l) (y := 1)
      (d • 𝟙 _) (d • 𝟙 _) := by
  unfold Covers.Played
  rw [NatTrans.app_nsmul]
  exact (Tape.says_id _).nsmul _

private lemma test_piece (d : ℕ) (e : ∀ x ∈ U, φ x = d) :
    u.shade i p n U ≫ u.click i p n ≫ u.readout φ i p n =
      u.shade i p n U ≫ u.click i p n ≫ (d • 𝟙 _) :=
  (u.visit i).dark _ (u.spent φ i p n) (played_nat p n (u.visit i) ∞ 0 (u.k i) d)
    (u.hue φ i p n U d e)

private lemma sum_test {D : Type*} [Category* D] [Preadditive D] {x y : D}
    {u v : x ⟶ x} {c : x ⟶ y} {f : y ⟶ y}
    (h : u + v = 𝟙 x)
    (k : u ≫ c ≫ f = u ≫ c ≫ ((1 : ℕ) • 𝟙 _))
    (z : v ≫ c ≫ f = v ≫ c ≫ ((0 : ℕ) • 𝟙 _)) :
    u ≫ c = c ≫ f := by
  rw [← Category.id_comp (c ≫ f), ← h, Preadditive.add_comp, k, z]
  simp

open Classical in
/-- Through click, on every finite reduction the screen gives exactly
the shade projector of the sheet. -/
public theorem shade_screen (U : Clopens ArchSector)
    (φ : LocallyConstant ArchSector ℤ) (flag : ∀ x, φ x = if x ∈ U then 1 else 0)
    (i : W.α) (p : Nat.Primes) (n : ℕ) :
    u.shade i p n U ≫ u.click i p n =
      u.click i p n ≫ (channel C p n).map ((u.screen φ).raw i) := by
  have h : u.shade i p n U + u.shade i p n Uᶜ = 𝟙 _ :=
    (Sheet.base C).shade_add_compl (u.visit i).valid _ _ (ArchPiece.asPlace U) 0 (u.k i)
  exact sum_test h
    (u.test_piece φ i p n U 1 (fun x hx => by simp [flag, hx]))
    (u.test_piece φ i p n Uᶜ 0 (fun x hx => by simp [flag, show x ∉ U from hx]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna
