module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Coupon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula


/-!
## Ribbon tunnel decoders for primary switches and unary operations
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory P2 SharedCat
open QSlot

variable {C : Context} {W : WX C} {p q : W.Pose}

abbrev symbol (A : Primary) : WW Unit := .atom (.plus A) ()

open Classical in
def moveKey {d : Type} (i j : d) : WKey d :=
  if i = j then .glob else .edge i j 0

def moveLogo {d : Type} (A : Primary) (i j : d) : Logo d where
  p := default
  key := moveKey i j
  rows := (symbol A).ι
  cols := (symbol A).ι
  mark z := (symbol A).coeff.act _ (z j / z i)

lemma gate_key {u : W.α → Spoke} (hu : Spoke.Ctrl W.b.u u)
    (i j : W.I) (a) :
    ((hu.gate i j).key a).Parallel (moveKey i j) := by
  unfold Spoke.Ctrl.gate moveKey
  split <;> constructor

section
open WX.Pose.Lays
variable [Nonempty W.α] {X Y : W.α → Ribbon}
    (hx : p.Lays X) (hy : q.Lays Y) (i : W.α)

def March (A : Primary) (x : Wrd Unit) :=
  ∃ c, x = .ins (.plus A) () c

omit [Nonempty W.α] in
lemma march_mat {A} {x y} (mx : March A x) (my : March A y)
    (r s : W.I) (u : Spoke) (z) :
    HEq ((u.go r s x y).op.mat (moveLogo A r s).p z)
      ((moveLogo A r s).mark z) := by
  obtain ⟨a, rfl⟩ := mx
  obtain ⟨b, rfl⟩ := my
  exact heq_of_eq (u.go_stage r s _ z (symbol A) (fun _ => a) (fun _ => b))

omit [Nonempty W.α] in
lemma branded_go {A} (mx : March A (X i).coeff) (my : March A (Y i).coeff)
    (hs : ∀ i, (X i).Switch (Y i)) :
    Branded i (moveLogo A p.root q.root) (hx.goGate hy) :=
  ⟨_, _, (hx.go_works hy hs).horizontal _, gate_key (W := W) (hy.edge p) _ _ i,
    march_mat mx my p.root q.root (p.edge Y i)⟩

abbrev cargo (C : Context) (X : Ribbon) := (X.wire C).dressE

/-- Pointwise tunnel with endpoints at wide caps. -/
abbrev passage (L : Logo W.I) (ks) (m : (X i).wide C ⟶ (Y i).wide C)
    {a b : W.Cap} (ha : ((X i).wide C).High (a i))
    (hb : ((Y i).wide C).High (b i)) (pay : m.Allows (a i) (b i)) (Z) :=
  Tunnel i L ks (hx.wireBox.boxE a) (hy.wireBox.boxE b) Z
    (cargo C (X i) (a i)) (cargo C (Y i) (b i))
    ((Glass.rat _).push.map (m.onE ha hb pay))

theorem passage_go {A} (mx : March A (X i).coeff) (my : March A (Y i).coeff)
    (hs : ∀ i, (X i).Switch (Y i)) {a b : W.Cap}
    (pay : ∀ i, (X i).Pays (Y i) (a i) (b i))
    (ha : ((X i).wide C).High (a i))
    (hb : ((Y i).wide C).High (b i))
    (fee : (Ribbon.res C (X i) (Y i)).Allows (a i) (b i))
    {Z : W.T} (h : hx.top a + hx.charge hy ≤ Z)
    (r : Rectangular (W := W) (Z - hy.top b)) :
    passage hx hy i (moveLogo A p.root q.root) ((hy.gate p).cuts W.dial)
      _ (a := a) (b := b) ha hb fee Z := by
  intro _ _
  have le := fun i => (hs i).star
  let f := hx.goSat hy le
  refine ⟨_, _, f.advance (hx.gain hy a b), hx.goGate hy, hx.gate_restr hy le _,
    hx.gain_exact hy a b, ?_, branded_go hx hy i mx my hs, h, ?_, ?_⟩
  · intro U V k l
    have e := (hx.paid_go hy hs pay).agrees f U V k l
    exact (congrArg (_ ≫ ·) e).trans (hx.π_goSat hy hs U V l)
  · exact congrArg _ ((hx.onE_go hy hs pay).sees i ha hb)
  · exact pins_rect (hy.wireBox.boxE b) (fun j c => (hy.spokes_pinCut hy.valid_word j c).reg.head) r

def literalLogo (d : Type) {R S : Type} (m : Matrix R S ℤ) : Logo d where
  p := default
  key := .glob
  rows := R
  cols := S
  mark _ := m.castInt _

variable {x y : W.α → Wrd Unit}
    (tx : p.Lays (fun i => (X i).tag (x i))) (ty : p.Lays (fun i => (X i).tag (y i)))
    (light : W.b.Light)
    {f : ∀ i, Matrix (y i).ι (x i).ι ℤ} (hf : Wrd.UnaryCtrl W.b.u x y f)

include light hf

omit [Nonempty W.α] in
lemma branded_unary :
    Branded i (literalLogo W.I (f i)) (W.realize [] 0 (p.unary f)) := by
  refine ⟨_, _, (hf.works light p.root).horizontal _, .glob, fun z => heq_of_eq ?_⟩
  rfl

omit light hf in
lemma bore_open {I T : Type*} [Finite I] [LinearOrder I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {X Y : Sh I T C} {ps qs : List (Cut T)} {a : T}
    (F : Sat (QSlot X ps) (QSlot Y qs) a) (G : Sat X Y a)
    (h : ∀ U V k, (π X ps).app U ≫ F.app U V k =
      G.app U V k ≫ (π Y qs).app V) (r : Restr Y [] qs) :
    Bore (ks := []) (b := a) F G r := by
  have e := π_res _ _ _ r
  erw [π_nil, Category.id_comp] at e
  intro U V k _
  erw [π_nil, NatTrans.id_app, Category.id_comp, e]
  exact h U V k

variable {a b : W.Cap}

theorem passage_unary
    (eqv : ∀ i, (x i).coeff.IsEquivariant (y i).coeff (f i))
    (le : a ≤ b)
    (ha hb)
    (pay : (Ribbon.arrow C ((X i).tag (x i)) ((X i).tag (y i)) (f i)).Allows (a i) (b i)) :
    passage tx ty i (literalLogo W.I (f i)) [] _ (a := a) (b := b) ha hb pay (ty.top b) := by
  intro _ _
  have k := tx.unary_top ty le
  refine ⟨_, _, tx.unarySat ty f, W.realize [] 0 (p.unary f), by simp [Restr], k,
    ?_, branded_unary _ light hf, k, ?_, reg_refl (ty.wireBox.boxE b)⟩

  · exact bore_open _ (W.realizeX 0 (p.unary f)) (tx.π_unarySat ty light hf) _
  · have map := (tx.sail_arrow ty light hf eqv).onE_of_le
      (a := a) (b := b) (by exact le) k
    exact congrArg _ (map.sees i ha hb)

end

variable {d J : Type} [Fintype d] [LinearOrder d] {z : Plot C d J}
open scoped Entries

abbrev Cap := Wide.Pole (Place ℚ)
abbrev cap (a : Cap) : Caps budget.u := Ctrl.const _ a

abbrev cargos (C : Context) (X : J → Ribbon) (a : J → Cap) : J → Dress C :=
  fun j => cargo C (X j) (a j)

/-- Coupon for an E-slot family seen on layouts of common pose. -/
structure Mount (z : Plot C d J) (p : z.W.Pose) (X : J → Ribbon) (a : J → Cap)
    extends Coupon z (cargos C X a) where
  high (j) : ((X j).wide C).High (a j)
  fits (j) : p.Lays (fun _ => X j)
  right (j) : toCoupon.box j = (fits j).wireBox.boxE (cap (a j))

instance Panel.one (z : Panel C d) : Nonempty z.W.α := ⟨()⟩

namespace Mount
variable {p q : z.W.Pose} {X Y : J → Ribbon} {a b : J → Cap}
    (x : Mount z p X a) (y : Mount z q Y b)

abbrev load {m : ∀ j, (X j).wide C ⟶ (Y j).wide C}
    (r : ∀ j, (m j).Allows (a j) (b j)) :
    cash (cargos C X a) ⟶ cash (cargos C Y b) :=
  fun j => (Glass.rat C.R).push.map ((m j).onE (x.high j) (y.high j) (r j))

theorem go (P : Pen z)
    {A} (mx : ∀ j, March A (X j).coeff) (my : ∀ j, March A (Y j).coeff)
    (hs : ∀ j, (X j).Switch (Y j))
    (pay : ∀ j, (X j).Pays (Y j) (a j) (b j))
    (r : ∀ j, (Ribbon.res C (X j) (Y j)).Allows (a j) (b j))
    {ks} (s : z.Simple ks)
    (gate : ∀ j, z.l.cuts j ks = ((y.fits j).gate p).cuts z.W.dial)
    {D} (d : z.l.Top D)
    (fee : ∀ j, (x.fits j).charge (y.fits j) ≤ (z.l.posn j).lin D) :
    (x.touch P).OK (y.touch P) (x.load y (m := fun j => Ribbon.res C (X j) (Y j)) r) := by
  apply x.drill y.toCoupon P s (moveLogo A p.root q.root) d
  intro j
  rw [gate j, x.right j, y.right j]
  intro Z _ h
  exact passage_go (x.fits j) (y.fits j) () (mx j) (my j)
    (fun _ => hs j)
    (a := cap (a j)) (b := cap (b j))
    (fun _ => pay j) (x.high j) (y.high j) (r j)
    ((add_le_add_right (fee j) _).trans h)

variable {u v : J → Wrd Unit}
    (x : Mount z p (fun j => (X j).tag (u j)) a)
    (y : Mount z p (fun j => (X j).tag (v j)) b)
    (P : Pen z)

theorem unary {f : ∀ j, Matrix (v j).ι (u j).ι ℤ}
    (h : ∀ j, Wrd.Unary (u j) (v j) (f j))
    (e : ∀ j, (u j).coeff.IsEquivariant (v j).coeff (f j))
    (le : ∀ j, a j ≤ b j)
    (r : ∀ j, (Ribbon.arrow C ((X j).tag (u j)) ((X j).tag (v j)) (f j)).Allows (a j) (b j))
    (L : Logo d) (same : ∀ j, L = literalLogo d (f j)) :
    (x.touch P).OK (y.touch P)
      (x.load y (m := fun j => Ribbon.arrow C _ _ (f j)) r) := by
  apply x.tunnel y.toCoupon P Plot.nil y.top le_rfl L
  intro j
  change Tunnel _ _ [] _ _ (y.box j).d _ _ _
  rw [same j, x.right j, y.right j]
  exact passage_unary (p := p) () (X := fun _ => X j)
    (x := fun _ => u j) (y := fun _ => v j)
    (x.fits j) (y.fits j) (Log.Budget.light_finite budget)
    (f := fun _ => f j) ((h j).ctrl _) (a := cap (a j)) (b := cap (b j))
    (fun _ => e j) (fun _ => le j) (x.high j) (y.high j) (r j)

end Mount
end BSD.P4.Motion

end

/-!
## Rigging scenes in a plot
-/

@[expose] public noncomputable section
namespace BSD.P4.Motion.Exhibit
open P2 Rect SharedCat

variable {B : Basin} {Ω : Set ℝ} {d J : Type} [Fintype d] [LinearOrder d]
    (e : Exhibit B Ω d J) {s : Rect.Scene}

abbrev Sight (s : Rect.Scene) := (s.face : Set ℝ) ⊆ e.focus

variable (h : e.Sight s)

abbrev nom (B : Basin) := Backdrop.nominal B.toContext

include h in
lemma lay_nom : ∃ p : e.z.W.Pose, p.Lays (fun _ => (nom B).ribbon s) := by
  apply WX.Covers.lays (i := ())
  · refine ⟨e.z.singleton, ?_⟩
    rw [Backdrop.ribbon_axes, Backdrop.nominal_foot]
    exact h.trans e.focus_all
  · exact (nom B).ribbon_valid (h.trans e.focus_axes)

def pose := (e.lay_nom h).choose

lemma pose_nom : (e.pose h).Lays (fun _ => (nom B).ribbon s) :=
  (e.lay_nom h).choose_spec

abbrev root := (e.pose h).root

lemma k_root : e.k (e.root h) = s.root := (e.pose_nom h).root ()

lemma k_face {i} : e.k i ∈ s.face ↔ i = e.root h ∨ i ∈ (e.pose h).leaves :=
  (e.pose_nom h).mem_face () i

omit [Fintype d] [LinearOrder d] in
include h in
lemma r_focus : s.root ∈ e.focus := h s.root_mem

lemma r_active : e.root h ∈ e.A :=
  (e.k_focus _).mp (by rw [k_root]; exact e.r_focus h)

lemma leaf_active {i} (hi : i ∈ (e.pose h).leaves) : i ∈ e.A :=
  (e.k_focus _).mp (h ((e.k_face h).mpr (.inr hi)))

lemma lay (j) (w : Wrd Unit) :
    (e.pose h).Lays (fun _ => ((e.D j).loom s).tag w) := by
  have hx : ((e.D j).loom s).Valid _ :=
    (e.D j).ribbon_valid (s := (e.D j).star s) (h.trans e.focus_axes)
  refine ⟨.of_cover (hx.tag _) (i := ()) ⟨e.z.singleton, ?_⟩,
    ⟨fun _ => (e.pose_nom h).root (), fun _ => (e.pose_nom h).leaves ()⟩⟩
  change ((e.D j).ribbon ((e.D j).star s)).axes _ ⊆ _
  rw [Backdrop.ribbon_axes]
  exact Set.union_subset (h.trans e.focus_all) (e.live_all j)

open LegTwist

abbrev spike (i : d) : Spoke :=
  ((nom B).star s).uniform.spoke (e.k i)
abbrev spur (i : d) : Cut (TT d) :=
  edgeCut i (e.root h) (e.spike (s := s) i).seamCut
abbrev spurs :=
  (e.pose h).nodes.map (e.spur h)

lemma spur_tooth {i} (hi : i ∈ (e.pose h).leaves) :
    e.z.l.Tooth (e.spur h i) :=
  .edge (e.leaf_active h hi) (e.r_active h) _

lemma lin (j) (D) :
    (e.z.l.posn j).lin D = seat d ((e.r j).dilation D) := rfl

lemma lin_pair (j i k) (x : Seam) :
    (e.z.l.posn j).lin (pair i k x) =
      pair i k (Ctrl.const _ ((e.r j).s • x)) := by
  rw [lin, Desk.Scale.pair_dil]
  exact LegTwist.ext (Twist.const_pair ..)
    (funext fun _ => ClosedLeg.ext (funext fun _ => rfl))

lemma lin_unary (j i) (x : Pole) :
    (e.z.l.posn j).lin (unary i x) =
      unary i (Ctrl.const _ ((e.r j).s • x)) := by
  rw [lin, Desk.Scale.unary_dil]
  exact LegTwist.ext (Twist.const_unary ..)
    (funext fun _ => ClosedLeg.ext (funext fun _ => rfl))

lemma spur_cut (j w) {i} (hi : i ∈ (e.pose h).leaves) :
    (e.z.l.posn j).cut (e.spur h i) = (e.lay h j w).cut i := by
  apply Subtype.ext
  rw [TMap.coe_cut, WX.Pose.Lays.coe_cut]
  change _ = pair i (e.root h) ((e.lay h j w).seam i)
  refine (e.lin_pair j i (e.root h) (e.spike (s := s) i).seam).trans ?_
  apply congrArg (pair i (e.root h))
  apply Ctrl.ext
  funext a
  rw [(e.lay h j w).seam_apply hi]
  exact ((e.zoom j).spoke h ((e.k_face h).mpr (.inr hi))).seam.symm

lemma spur_cuts (j w) :
    e.z.l.cuts j (e.spurs h) = (e.lay h j w).box.ps := by
  unfold Line.cuts spurs
  rw [List.map_map, WX.Pose.Lays.box_ps]
  exact List.map_congr_left (fun i hi =>
    e.spur_cut h j w (((e.pose h).mem_leaves i).mpr hi))

lemma spurs_tooth : ∀ c ∈ e.spurs h, e.z.l.Tooth c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  exact e.spur_tooth h (((e.pose h).mem_leaves i).mpr hi)

lemma at_zero (j w) : e.z.l.posn j 0 = (e.lay h j w).box.d := by
  have eq : e.z.l.posn j 0 = seat d (rectangle (e.r j).base) := by
    change seat d ((e.r j).posn 0) = _
    rw [Desk.Scale.posn_def, map_zero, add_zero]
  rw [eq, seat_rect]
  change _ = rectangle (e.lay h j w).base
  congr 1
  funext i
  exact Ctrl.ext (funext fun _ => (e.placed j i).symm)

abbrev tack (i : d) (a : Cap) : TT d :=
  unary i (Pole.uniform a)

def Moves (a : Cap) (A : J → Cap) :=
  ∀ j, A j = (e.r j).s • a

omit [Fintype d] [LinearOrder d] in
lemma moves_zero : e.Moves 0 (fun _ => 0) := fun _ => (smul_zero _).symm

lemma tack_top {i} (hi : i ∈ e.A) (a) : e.z.l.Top (tack i a) :=
  Desk.top_unary hi _

lemma tack_lin {a : Cap} (j i) {b : e.z.W.Cap} (hb : ∀ k, b k = (e.r j).s • a) :
    (e.z.l.posn j).lin (tack i a) = e.z.W.pole i b := by
  rw [tack, lin_unary, WX.pole_apply]
  congr 1
  apply Ctrl.ext; funext k
  rw [Ctrl.uniform_apply, hb, Pole.uniform_smul]
  rfl

lemma tack_pos {a A} (m : e.Moves a A) (j w) :
    e.z.l.posn j (tack (e.root h) a) = (e.lay h j w).top (cap (A j)) := by
  have eq := (e.z.l.posn j).add 0 (tack (e.root h) a)
  rw [zero_add, e.at_zero h j w, e.tack_lin (b := cap (A j)) j _ (fun _ => m j)] at eq
  exact eq

abbrev tell (s : Rect.Scene) (w : J → Wrd Unit) (j) :=
  ((e.D j).loom s).tag (w j)

structure Role where
  voice : Wrd d
  w : J → Wrd Unit
  sing : e.z.l.Voice voice
  eqn (j) : e.z.l.word j voice = (w j).reaxis (fun _ => e.root h)

abbrev lyric (Y : Primary) (a : ℝ) : Wrd Unit :=
  Wrd.ins (.plus Y) () a

abbrev tone (s : Rect.Scene) (Y : Primary) (c : ℝ) (j) :=
  lyric Y ((e.D j).cut s.root c)

@[instance_reducible] def solo (Y : Primary) (c : ℝ) : e.Role h where
  voice := Wrd.ins (.plus Y) (e.root h) ((nom B).cut s.root c)
  w := e.tone s Y c
  sing := Desk.voice_ins (e.r_active h) _ _
  eqn j := by
    unfold tone
    rw [(e.zoom j).cut (e.r_focus h)]
    rfl

@[instance_reducible] def soloUnit : e.Role h where
  voice := 1
  w _ := 1
  sing := Desk.voice_one
  eqn _ := rfl

namespace Role
variable {e h} (r : e.Role h)

abbrev tray : Tray d := ⟨r.voice, e.spurs h⟩
abbrev cast := e.tell s r.w
lemma lay (j) : (e.pose h).Lays (fun _ => r.cast j) := e.lay h j _

lemma tray_eq (j) : e.z.trayAt r.tray j = (r.lay j).box.toTray :=
  WX.Tray.ext (funext fun _ => r.eqn j) (e.spur_cuts h j _)

variable {a : Cap} {A : J → Cap} (m : e.Moves a A)
include m

lemma boxE (j) :
    e.z.boxAt r.tray (tack (e.root h) a) j = (r.lay j).wireBox.boxE (cap (A j)) :=
  WX.Box.ext (congrArg WX.Tray.w (r.tray_eq j)) (congrArg WX.Tray.ps (r.tray_eq j))
    (e.tack_pos h m j _)

abbrev High (r : e.Role h) (A : J → Cap) :=
  ∀ j, ((r.cast j).wide B.toContext).High (A j)

lemma seesE (hi : r.High A) (j) :
    (e.z.boxAt r.tray (tack (e.root h) a) j).Sees ()
      (cargo B.toContext (r.cast j) (A j)) := by
  rw [r.boxE m]
  exact (r.lay j).records.seesE (cap (A j)) () (hi j)

@[instance_reducible] def mount (hi : r.High A) :
    Mount e.z (e.pose h) r.cast A where
  t := r.tray
  D := tack (e.root h) a
  top := e.tack_top (e.r_active h) _
  voice := r.sing
  cuts := fun c hc => (e.spurs_tooth h c hc).notch
  valid j := (r.seesE m hi j).valid
  subset j := (r.seesE m hi j).subset
  addr j := (r.seesE m hi j).addr
  high := hi
  fits := r.lay
  right := r.boxE m

end Role

variable {t : Rect.Scene} (k : e.Sight t)

lemma spur_port (st : s ≤ t) :
    ∃ ks, e.z.Simple ks ∧ ∀ j w,
      e.z.l.cuts j ks = ((e.lay k j w).gate (e.pose h)).cuts e.z.W.dial := by
  by_cases eq : e.root h = e.root k
  · refine ⟨[], Plot.nil, fun j w => ?_⟩
    rw [(e.lay k j w).gate_same _ eq]
    rfl
  have leaf : e.root h ∈ (e.pose k).leaves :=
    ((e.k_face k).mp (st.1 ((e.k_face h).mpr (.inl rfl)))).resolve_left eq
  refine ⟨[e.spur k (e.root h)], Plot.single (e.spur_tooth k leaf), fun j w => ?_⟩
  exact (congrArg (fun x => [x]) (e.spur_cut k j w leaf)).trans
    ((e.lay k j w).cuts_move _ eq).symm

open P3.Stars

lemma spur_price (st : s ≤ t) (Y : Primary) (c d' : ℝ) :
    ∃ D, e.z.l.Top D ∧ ∀ j,
      ((e.solo h Y c).lay j).charge ((e.solo k Y d').lay j) =
        (e.z.l.posn j).lin D := by
  let cost := (((nom B).star s).uniform.connector ((nom B).star t).uniform).cost Y
  refine ⟨tack (e.root k) cost, e.tack_top (e.r_active k) _, fun j => ?_⟩
  refine (e.tack_lin j (e.root k) ?_).symm
  intro i
  have le := (Aster.uniform_le ..).mpr ((e.D j).toLens.star_le_star.mpr st)
  refine (((e.solo h Y c).lay j).ticket_eq_charge i _ le).trans ?_

  exact ((e.zoom j).connector st k).cost Y

open _root_.CategoryTheory CategoryTheory

variable {p : Site} {s t : p.cfg.Plays} {Y Z : Primary}
    {a b : PVec p.cfg} {c d' : ℝ}

abbrev pole (r : ℝ) (a : PVec p.cfg) (j : J) : Cap := (e.D j).pole r a

omit [LinearOrder d] in
lemma moves_pole {r} (hr : r ∈ e.focus) (a : PVec p.cfg) :
    e.Moves ((nom B).pole r a) (e.pole r a) := by
  intro j
  ext v
  rw [Finsupp.smul_apply, smul_eq_mul]
  unfold pole
  by_cases hv : v ∈ Common.Splaces ℚ p.S
  · let u : p.cfg.V := ⟨v, hv⟩
    change _ = _ * (nom B).pole r a u.val
    rw [Lens.pole_val]
    exact ((e.D j).toLens.pole_val r a u).trans ((e.zoom j).depth hr _)
  rw [Lens.pole_off _ _ _ hv, Lens.pole_off _ _ _ hv, mul_zero]

variable (P : Pen e.z)

abbrev car (y : p.Admits Y) (hs : e.Has s) (ha : (bill B p).High s c a) :
    Mount e.z (e.pose hs) (fun j => (e.D j).play Y s.val c) (e.pole s.val.root a) :=
  (e.solo hs Y c).mount (e.moves_pole (e.r_focus hs) a)
    (fun j => (e.D j).wideHigh y (e.high j hs ha))

abbrev light (y : p.Admits Y) (hs : e.Has s) (ha : (bill B p).High s c a) :
    Touch P (e.sec Y s c a) :=
  (e.car y hs ha).touch P

theorem ok_ride (y : p.Admits Y) (ht : e.Has t)
    (q : (bill B p).Trip s t c a d' b) :
    (e.light P y (e.also q.le ht) q.src).OK (e.light P y ht q.dst) (e.ride y ht q) := by
  have hs := e.also q.le ht
  obtain ⟨ks, n, g⟩ := e.spur_port hs ht q.le
  obtain ⟨D, u, f⟩ := e.spur_price hs ht q.le Y c d'
  refine (e.car y hs q.src).go (e.car y ht q.dst) P
    (A := Y) (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) ?_ ?_
    (fun j => (e.D j).allowPole y (e.trip j ht q) (e.here ht)) n
    (fun j => g j (e.tone t.val Y d' j)) u (fun j => (f j).le)
  · intro j
    exact Ribbon.Switch.primary (X := (e.D j).loom s) (Y := (e.D j).loom t)
      ((Aster.uniform_le ..).mpr ((e.D j).toLens.star_le_star.mpr q.le)) le_rfl
      ((Aster.canSwitch_uniform ..).mpr ((e.D j).toLens.canSwitch q.le q.cut)) Y
  · intro j
    exact .switch ((e.D j).play_pay y q.le (e.trip j ht q).pay)

theorem ok_coeff (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z)
    (hs : e.Has s) (ha : (bill B p).High s c a) :
    (e.light P y hs ha).OK (e.light P z hs ha) (e.coeff y z f hs ha) :=
  Mount.unary
    (u := e.tone s Y c) (v := e.tone s Z c) (X := fun j => (e.D j).loom s)
    (a := e.pole s.val.root a) (b := e.pole s.val.root a)
    (e.car y hs ha) (e.car z hs ha) P
    (f := fun _ => f.hom.matrix)
    (fun j => Wrd.Unary.hom (x := symbol Y) (y := symbol Z) f.hom ((e.D j).cut s.val.root c))
    (fun _ => f.hom.isEquivariant) (fun _ => le_rfl)
    (fun j => ((e.D j).wArrow_fits f (e.here hs) c).refl _)
    (literalLogo d f.hom.matrix) (fun _ => rfl)

end BSD.P4.Motion.Exhibit

end
end OAI.NumberTheory.BirchSwinnertonDyer
