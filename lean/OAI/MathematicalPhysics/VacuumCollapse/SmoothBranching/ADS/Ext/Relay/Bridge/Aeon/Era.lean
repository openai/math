module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Teller
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.Gale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber

/-!
# The bridge weather in the relay

Putting together the charged pose, calibration and visibility
criteria for actual lantern-fed bridge tracks.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.Fast

section

open Ultra ZoomCalc

open Silo Lantern Wax Zinc VistaTop

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Screen]

variable [PiecerAll]

section
variable [Checked]

private lemma all_token (X : Token) (r : Part X.role) :
    X.Valid ↔ ∃ i, X = idx i := by
  rw [Token.Valid,Checked.slots r]
  apply exists_congr
  intro i
  exact ⟨fun ⟨a,b⟩ => congrArg₂ Token.mk a b, by rintro rfl; exact ⟨rfl,rfl⟩⟩

private lemma only (X : Token) : bridge X ↔ X = idx 0 := by
  constructor
  · rintro ⟨v,r⟩
    obtain ⟨i,rfl⟩ := (all_token X (.inl r)).mp v
    have z : i = 0 := by simpa [idx,role] using r
    subst i; rfl
  · rintro rfl
    exact ⟨(all_token _ (.inl rfl)).mpr ⟨_,rfl⟩,rfl⟩

variable [Zoom]
variable {i : Track} {a : Take}

private lemma token_track (h : Plays i a) (e) :
    token a.role a.color e = idx i := by
  rw [token,h.role,h.col,Checked.slot]
  rfl

end

variable [Aperture] [Vista] [Bell] [Rider]
variable [PaidLantern] [Forecast.Ready]

/-! ## The painted shot in service -/

section
variable [Checked] [Ember]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {i : Track} {a : Take} {y : Stagebill} {t : Toll}

private lemma paint (hp : p.OK) (hy : y.OK p) (k : a.At y t) (h : Plays i a)
    (cap : t.cap = 0) (e) :
    Painted (stick i) Calendar.dw y.b e (a.gear t) (dressed i y.b e) := by
  have f (e) : a.half e = dressed i y.b e := funext (h.half hy k.eq e)
  have lt := tests hp i
  have g : a.gear t = Lantern.gear (stick i) y.b t := by
    have tile : a.role.tiled = true := by rw [h.role,role]; split <;> rfl
    have cell : a.cell = (stick i).cell := by rw [Take.cell,h.role,h.col]; rfl
    have port : (dressed i y.b false 0).port = _ := (lt.glows hy).port false 0
    rw [Take.gear,cell,f,port,tile,k.eq]; rfl
  have r := k.roomy
  rw [k.eq] at r
  have b := budget hp hy r
  refine ⟨rfl,?_,cap,?_,?_,?_⟩
  · rw [g]
    exact lt.lit hy t b e
  · apply le_trans _ b.1
    unfold Lantern.cost
    gcongr
    exact le_add_of_nonneg_right hy.nonneg
  · rw [← f]
    exact ⟨_,fun v => (((Ember.dressed hp hy k.pays).calm v).shot e : _)⟩
  · obtain ⟨n,v,_⟩ := lt.chimes hy hy rfl; exact ⟨n,v⟩

end

variable [Geod.RoundTheory] [Margin]
  [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Province.Trust] [Shelf]
variable [OrbitalTheory] [Arch.Fastener]
variable [Peaks] [Iron] [Treasury]
variable [Single] [Hill]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

private lemma horizon {p : Province} {g : Ensemble} (hp : p.OK) (hg : g.OK p) :
    Horizon g.coupon Calendar.slow where
  coast d := by
    rw [day_eq]
    have e := hg.day d
    exact coast hp e (Bridge.tiny hp) (Arch.Fastener.markers hp e)
  weather i := weathered hp hg (PaidLantern.wax hp _ (board.ready i))
  year i d := by
    rw [day_eq]
    exact ⟨_,(Single.tests hp i).year (hg.day d)⟩
  view := Hill.view hp hg
  rich := Treasury.rich hp hg

end

variable [Checked]
variable [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable [Peaks.OK] [Drizzle.Theory]

/-! ## Stamp -/

section
variable [Ember] [Mounts]

private lemma stamp {r} (part : Part r) : Contract r := by
  intro _ _ _ _ p g hp hg
  have H := horizon hp hg
  constructor
  · intro X role v
    obtain ⟨i,rfl⟩ := (all_token X (role.symm ▸ part)).mp v
    exact H.polished i
  · intro s₀ d a t earned choose role cap k _ e
    obtain ⟨i,h⟩ := findPlays (role.symm ▸ part) k.plays
    have f : a.half e = dressed i (g.coupon.day d) e := by
      rw [day_eq]
      exact funext (h.half (hg.day d) k.eq e)
    rw [token_track h,f]
    refine H.ride earned (by rwa [← h.role,role]) ?_ ?_ _
    · rw [day_eq]
      exact paint hp (hg.day d) k h cap e
    · intro v
      rw [← token_track h e,← f,Take.half,k.eq,← day_eq]
      exact H.rich.hops _ _ k.plays ..

theorem bridgeStamp : BridgeStamp := ⟨stamp (.inl rfl)⟩
theorem mateStamp : MateStamp := ⟨stamp (.inr rfl)⟩

end

/-! ## The incidence tests -/

theorem saint [Warden.DriftTheory] [Wind.Sextant] : Saint where
  beam {_ _ _ _ p g} hp hg upper pair τ tolls := by
    have H := horizon hp hg
    have lt := tests hp 0
    have k := H.sweep (evolving hp hg pair) (lt.abides hg)
    refine ⟨_,?_,H.beam k only τ,?_⟩
    · apply Wind.Sextant.points hp board.plate_zero hg upper pair lt
      refine H.spinning k upper ?_
      intro j hj v
      have tick := tolls j hj v
      constructor
      · intro x _
        rw [Rotate.Iso.pos_az_shift,tick.nom]
        simp
      · intros; rw [add_zero,tick.x]
      · intros; rw [add_zero,tick.ζ]
      · intros; rw [add_zero,tick.a]
    · intro y hy v z awash low
      have e : g.y.b.hall.d = y.b.hall.d := by rw [hg.y.hall,hy.hall]
      have s := (horizon hp (Stagebill.OK.solo hy)).signal false
      exact ⟨_,(only _).mpr rfl,(lt_trans (by norm_num) (s.clears e awash low))⟩
  sight {_ _ _ _ p g} hp hg _ _ d {a} plays eq role _ := by
    have H := horizon hp hg
    have hy := hg.day d
    obtain ⟨i,h⟩ := findPlays (.inl role) plays
    have r : i = 0 := by simpa [Bridge.role] using h.role.symm.trans role
    subst i
    rw [day_eq] at eq
    have f : a.half = dressed 0 (g.coupon.day d) := by
      rw [day_eq]
      exact funext (fun e => funext (h.half hy eq e))
    constructor
    · have u := (season hp hy).coins.d.pow (s 630)
      exact ⟨_,⟨_,u.price,u.low⟩,fun v x => congrFun (h.band hy eq v) x⟩
    · rw [f]
      intros; rfl
    · rw [f]
      rintro e v l _ rfl lit _
      exact H.rises lit
    · rw [f]
      intro _ _ _ _ _ loc lit charge _ cheap ask
      refine H.looks ?_ loc lit charge cheap ask
      obtain ⟨_,w⟩ := hp.depot.budget
      rw [day_eq]
      exact fun v x => hy.taut.wholesome w.err_tiny v x (w.wholesome x)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.bridgeStamp
  SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.mateStamp
  SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.saint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon
