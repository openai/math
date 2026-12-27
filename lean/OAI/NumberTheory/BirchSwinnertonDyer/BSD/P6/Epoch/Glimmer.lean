module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Qual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.BeamInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Portrait.Gaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Occupied

/-!
# Switch equivariance on the chamber
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Motion

namespace Portrait

variable {e : Epoch} {s : Finset ℝ} {R : Ray e.R.W.arch} {h : e.Covers R.G s}
variable (X Y : e.Portrait R h)
variable {d t d' t' : Rise lamp} {m m' : Finset Bool}

open scoped P4.Snake.Perf
open P4.Snake (stake)

abbrev op := X.scene.pose.go Y.scene.pose X.scene.band Y.scene.band

lemma fixed : FixedMat (X.op Y) := by
  intro i d g p k
  simp only [op, WX.Pose.go, Spoke.mat_go]
  exact HEq.rfl

variable (M : X.scene.Move Y.scene)

include M in
lemma exists_charge :
    ∃ v : Caps lamp,
      X.scene.charge Y.scene = (h.tm lamp).lin (stake Y.scene.rx v) := by
  by_cases same : X.scene.root = Y.scene.root
  · exact ⟨0, by rw [map_zero,map_zero,Roster.charge_zero same]⟩
  refine ⟨Ctrl.const _ ((Y.spur X.scene.root).cost e.V),?_⟩
  rw [h.tm_stake]
  suffices X.scene.lay.ticket Y.scene.lay =
      (Scale.cab lamp R.t).sc (Ctrl.const lamp ((Y.spur X.scene.root).cost e.V)) by
    rw [Roster.charge,WX.Pose.Lays.charge,this]; rfl
  refine Ctrl.ext (funext fun i => ?_)
  rw [X.scene.lay.ticket_eq_charge i Y.scene.lay (M.switch i).star,
    Ribbon.charge,
    Aster.charge_move _ (show (X.scene.band i).star.root ≠ (Y.scene.band i).star.root from same),
    Scale.sc_apply]
  exact (Y.zoom _ i).cost e.V

lemma plays_go {v : NT lamp s} (hv : X.scene.charge Y.scene ≤ (h.tm lamp).lin v) :
    h.Plays v ((h.ink lamp).push M.go) := by
  have := h.nonempty
  have : Nonempty (h.zone.wx R.fund.u).α := (inferInstance : Nonempty (ℕ × Cab R.t))
  have ca := X.trayOK.cuts
  have cb := Y.trayOK.cuts
  have cg : h.CutsOK (u := lamp)
      ((Y.scene.lay.gate X.scene.pose).cuts (h.wx lamp).dial) := by
    let i : (h.zone.wx R.fund.u).α := Classical.arbitrary (ℕ × Cab R.t)
    have sub := X.scene.lay.gate_cuts_sub i Y.scene.lay (M.switch i).star
    intro p hp
    apply cb
    exact sub hp
  have single := h.plays_works _ cg X.still Y.still
    (X.scene.lay.go_works Y.scene.lay M.switch) (X.fixed Y) hv
  have pay : h.Plays v ((h.ink lamp).push (X.scene.lay.goSlot Y.scene.lay)) := by
    rw [← X.scene.lay.descend_go Y.scene.lay M.switch]
    exact single.push_descend cg cb _ _
  unfold Roster.Move.go WX.Pose.Lays.goSat WX.Paint.push
  erw [Dab.sat_prepend _ ((h.ink lamp).da X.scene.w Y.scene.ps)]
  apply pay.prepend
  erw [WX.Pose.Lays.first, WX.Paint.da,Dab.map_res]
  exact h.theta_res _ ca cb _

abbrev margin (d t m d' t' m') := Y.crest d' t' m' - X.crest d t m

lemma tm_margin :
    (h.tm lamp).lin (X.margin Y d t m d' t' m') =
      X.scene.gain Y.scene (d.cab R.t) (t.cab R.t) m (d'.cab R.t) (t'.cab R.t) m' := by
  unfold margin Roster.gain
  rw [← X.tm_hat, ← Y.tm_hat, ← neg_sub (X.crest ..), map_neg,
      neg_eq_iff_eq_neg, neg_sub, eq_sub_iff_add_eq' ,← TMap.add, add_sub_cancel]

lemma buffer (x : ↥s) (v : Caps lamp) :
    ∃ q : Cut (NT lamp s), stake x v ≤ q.val ∧
      QSlot.Reg ((h.tm lamp).functor ⋙ X.scene.film) q := by
  let q : Cut (NT lamp s) := ⟨stake x (v ⊔ 0), map_nonneg _ le_sup_right⟩
  have f : (h.tm lamp).cut q =
      (h.wx lamp).poleCut x ((Scale.cab lamp R.t).sc (v ⊔ 0)) := by
    apply Subtype.ext
    rw [WX.coe_poleCut,sup_eq_left.mpr (map_nonneg (Scale.cab lamp R.t).sc le_sup_right)]
    exact h.tm_stake ..
  refine ⟨q,(stake x).monotone' le_sup_left,Theta.Plays.reg_of_scaled ?_⟩
  rw [f]
  exact ((h.ink lamp).da ..).reg ((X.scene.lay.spokes_pole X.scene.blank.valid x _).reg.head)


lemma plays_stroke
    (pay : X.scene.Pays Y.scene (d.cab R.t) (t.cab R.t) m (d'.cab R.t) (t'.cab R.t) m') :
    h.Plays (X.margin Y d t m d' t' m') ((h.ink lamp).push
      (M.stroke (d.cab R.t) (t.cab R.t) m (d'.cab R.t) (t'.cab R.t) m')) := by
  have := h.nonempty
  obtain ⟨v,hv⟩ := X.exists_charge Y M
  obtain ⟨q₁,l₁,r₁⟩ := Y.buffer Y.scene.rx (v - e.square d' t' m')
  obtain ⟨q₂,l₂,r₂⟩ := Y.buffer X.scene.rx (e.square d t m)
  obtain ⟨p,r,l⟩ := (M.credit pay).exists_regular
  refine Theta.Plays.of_refines_clear ((h.ink lamp).push_refines ((M.credit pay).refines M.go l))
    (((h.ink lamp).da ..).reg r) (X.plays_go Y M hv.le)
    ((X.tm_margin Y).ge) _ (r₁.add r₂) ?_
  rw [← sub_le_iff_le_add']
  rw [map_sub] at l₁
  refine le_trans (le_of_eq ?_) (add_le_add l₁ l₂)
  unfold margin crest emblem
  abel

lemma funding (le : X.scene.A ≤ Y.scene.A) (v : Rise lamp) :
    ∃ d t d' t', X.Lit d t ∧ Y.Lit d' t' ∧ v ≤ d ∧ v ≤ d' ∧
      X.scene.Funded Y.scene (d.cab R.t) (t.cab R.t) (d'.cab R.t) (t'.cab R.t) := by
  obtain ⟨a,ha⟩ := (Docking.spoke_valid none Y.A X.scene.root).bddBelow
  have g : X.scene.Leads Y.scene (min 0 a) := ⟨le,fun _ => min_le_left ..,
    fun _ _ _ hw => (min_le_right ..).trans (ha (Docking.times_none.mpr hw))⟩
  let d' := v ⊔ Y.thresh
  obtain ⟨d₀,h₀⟩ := g.adequate (d'.cab R.t)
  obtain ⟨d₁,h₁⟩ := R.cofinal d₀
  let d := (v ⊔ X.thresh) ⊔ d₁
  let t := X.high d
  obtain ⟨t₀,ht⟩ := h₀ (t.cab R.t)
  obtain ⟨t₁,h₂⟩ := R.cofinal t₀
  exact ⟨d,t,d',Y.high d' ⊔ t₁,X.lit (le_sup_right.trans le_sup_left) le_rfl,
    Y.lit le_sup_right le_sup_left,le_sup_left.trans le_sup_left,le_sup_left,
    ht _ _ (h₁.trans (Rise.cab_le _ le_sup_right))
      (h₂.trans (Rise.cab_le _ le_sup_right))⟩


lemma peek_static (f : X.home.y ⟶ Y.home.y)
    (g : X.Lit d t) (g' : Y.Lit d' t')
    (s : (X.seat Y f).Static)
    (p : (h.edge lamp).Equivar ((X.seat Y f).cut (d.cab R.t) (d'.cab R.t))
      (X.glint g) (Y.glint g')) :
    (h.jet true).Equivar (X.peek Y f d d') (X.flare true g) (Y.flare true g') := by
  rw [peek,(X.gauge true).cut_static _ s]
  exact (h.fiber true).square p

lemma inter_raw (N : X.home.Move Y.home) :
    X.pulse.Inter Y.pulse N.raw := by
  have := h.nonempty
  let M : X.scene.Move Y.scene := N.pull R.fundChange
  apply X.inter Y
  intro v
  obtain ⟨d,t,d',t',g,g',hd,hd',f⟩ := X.funding Y M.le v
  refine ⟨d,t,d',t',g,g',hd,hd',X.peek_static Y N.raw g g' M.static ?_⟩
  exact X.glint_spell Y g g' (M.spell g g' f)
    (X.plays_stroke Y M (f _)) (add_sub_cancel _ _).le



open Roster P6.Phase

variable {x : ℝ}

lemma fire_note {F : Flavor (ℕ × Cab R.t)}
    (kind : F = .exp 0 ∨ ∃ c, F = .stripe (fun _ => c))
    {hx : x ∈ X.scene.leaves} {bi : Bool} {w : (h.wx lamp).Depth}
    (k : X.scene.Tuned hx (R.fuel bi) w F) {v : NT lamp s}
    (fee : X.scene.arch w ≤ (h.tm lamp).lin v) :
    h.Fire bi v (note k) := by
  have cut : h.CutsOK (u := lamp) [(X.scene.ray hx).cut] := by
    rw [X.scene.ray_cut]
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨_,X.tm_blade x hx⟩
  rcases kind with rfl|⟨c,rfl⟩
  · exact k.fire h _ X.still cut _ X.trayOK.cuts fee
  · exact k.fire_stripe h _ X.still cut _ X.trayOK.cuts fee


lemma inter_reprise {F : Flavor Motion.Place} {bi}
    {hx : x ∈ X.home.leaves} {f : X.home.y ⟶ X.home.y}
    (hf : X.home.Reprise hx F f) (ok : X.home.Affordable hx F bi)
    (kind : F = .exp 0 ∨ ∃ c, F = .stripe (fun _ => c)) :
    X.pulse.Inter X.pulse f := by
  apply X.inter X
  intro v
  obtain ⟨w,k⟩ := (ok.pull R.fundChange).tune (R.fuel true) (fun _ => rfl)
  let l := v ⊔ X.thresh
  obtain ⟨d₀,_,u⟩ := X.scene.room_more (l.cab R.t) w
  obtain ⟨d₁,h₁⟩ := R.cofinal d₀
  let d := l ⊔ d₁
  let t := X.high d ⊔ X.high l
  have g : X.Lit d t := X.lit (le_sup_right.trans le_sup_left) le_sup_left
  have i : X.Lit l t := X.lit le_sup_right le_sup_right
  have sp := (hf R.fundChange (R.fuel true) k g i le_rfl (u.trans
    (room_mono (h₁.trans (Rise.cab_le _ le_sup_right)) le_rfl))).spell
  refine ⟨d,t,l,t,g,i,le_sup_left.trans le_sup_left,le_sup_left,
    X.peek_spell X f g i sp (z₀ := X.margin X d t _ l t _)
      (X.fire_note ?_ k ?_) (add_sub_cancel _ _).le⟩
  · rcases kind with rfl|⟨c,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c,rfl⟩
  · rw [X.tm_margin]
    exact le_sub_iff_add_le'.mpr sp.paid

abbrev leap (le : X.A ≤ Y.A) : X.home.y ⟶ Y.home.y :=
  e.hop h.zone Bgt.orb_plasma X.q Y.q le

lemma inter_adm {a} (k : Adm a X.q Y.q X.A Y.A) :
    X.pulse.Inter Y.pulse (X.leap Y k.le) := by
  have raw := X.inter_raw Y (fixedMove e h.zone Bgt.orb_plasma k)
  by_cases same : X.A.val.root = Y.A.val.root
  · rw [leap,e.hop_same _ _ k same]
    exact raw
  rw [leap,e.hop_adm _ _ k]
  apply raw.comp
  exact Y.inter_reprise (glow_reprise e h.zone _ k.le (fixed_leaf _ _ _ k.le same)) (solar_cost _)
    (Or.inl (solar_of_zero (Y.home.lag_plate id (by intros; rfl) _)))

lemma inter_leap (le : X.A ≤ Y.A) :
    X.pulse.Inter Y.pulse (X.leap Y le) := by
  obtain ⟨r,l,high⟩ := Short.existsCan le X.q Y.q
  obtain ⟨_,adm⟩ := Short.adm le high
  let Z : e.Portrait R h := ⟨r,Y.A⟩
  let i : Y.home.y ≅ Z.home.y :=
    ⟨Y.leap Z le_rfl,Z.leap Y le_rfl,by
      erw [leap,leap,hop_comp,hop_refl],by
      erw [leap,leap,hop_comp,hop_refl]⟩
  have step : Y.pulse.Inter Z.pulse i.hom := Y.inter_adm Z (Adm.same le_rfl rfl l)
  have back : Z.pulse.Inter Y.pulse (Z.leap Y le_rfl) :=
    show Z.pulse.Inter Y.pulse i.inv from step.inv (s := e.region s) i
  have eq : X.leap Z le ≫ Z.leap Y le_rfl = X.leap Y le :=
    e.hop_comp h.zone _ _ _ _ le le_rfl
  rw [← eq]
  exact (X.inter_adm Z adm).comp back

end Portrait

variable (e : Epoch) {s : Finset ℝ}

abbrev focus (q : ℝ → ℝ) (A : Short s) (R : Ray e.R.W.arch) (h : e.Covers R.G s) :
    e.Portrait R h :=
  ⟨q A.val.root,A⟩

lemma pal_map (hs : e.Zone s) (q : ℝ → ℝ) {A B : Short s} (f : A ⟶ B) :
    e.pal hs q A B ((e.plasma hs q).map f) :=
  fun R h => (e.focus q A R h).inter_leap (e.focus q B R h) (leOfHom f)

end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
