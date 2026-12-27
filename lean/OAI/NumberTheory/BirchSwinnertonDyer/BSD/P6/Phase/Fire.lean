module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Played
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.LitTime
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Occupied
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThetaHigh

/-!
# Equivariance of short phases via marking
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound
open Time hiding lamp
open Motion
open scoped Cut

section Fee
variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
  {s : Finset ℝ} {I : Type} {u : I → ℝ} (h : C.Covers G s)
open Log

lemma nominal_pay (x : NT u s) (hx : 0 ≤ (h.tm u).lin x) : 0 ≤ x := by
  erw [h.tm_lin, ← map_zero LegTwist.plain, LegTwist.plain_le_plain, Scale.tau_lin] at hx
  obtain ⟨p⟩ := h.nonempty
  refine Twist.le_iff_eval.mpr fun i => ?_
  rw [Twist.eval_zero]
  have t := Twist.le_iff_eval.mp hx (i,p)
  rw [Twist.eval_zero,Twist.eval_smul,Twist.eval_reindex] at t
  rw [Scale.len_apply] at t
  have hp := ((Scale.cab u k).place (i,p)).len_pos
  have z := smul_nonneg (inv_pos.mpr hp).le t
  rw [inv_smul_smul₀ hp.ne'] at z
  exact z

end Fee

section Cover
variable {I T D K : Type} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D] [IsDirectedOrder D]
  {ρ : RayData I D T}
  {P : Type*} [Category.{0} P] [Preadditive P] {B : Bimod.{0} P}

lemma respects_cover {X Y : Sh I T (Obj P)} {Z : K → Sh I T (Obj P)}
    {θ : Theta B X} {φ : Theta B Y} {ψ : ∀ k, Theta B (Z k)}
    (hx : IsPMat ρ X) (hy : IsPMat ρ Y)
    {m : ∀ k, Y ⟶ Z k} (h : AssemblyCover ρ m)
    (hm : ∀ k, φ.Natural (ψ k) (m k))
    {d} {f : Sat X Y d}
    (e : ∀ k, θ.Respects (ψ k) (f.append (m k))) :
    θ.Respects φ f := by
  refine (h.push (Obj.change B.inc)).sat_ext
    (hx.change B.inc).toIsSheaf (hy.change B.inc).toIsSheaf ?_
  intro k
  refine Sat.ext fun x y l => NatTrans.ext ?_
  funext c
  simpa [← (hm k).view] using! (e k).chart x y l c

variable {U : Type} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {a : TMap T U}

lemma plays_cover {Y : Sh I U (Obj P)} {Z : K → Sh I U (Obj P)}
    {θ : Theta B (a.functor ⋙ Y)} {ψ : ∀ k, Theta B (a.functor ⋙ Z k)}
    (hy : IsPMat ρ (a.functor ⋙ Y))
    {m : ∀ k, Y ⟶ Z k}
    (h : AssemblyCover ρ (fun k => Functor.whiskerLeft a.functor (m k)))
    (hm : ∀ k, θ.Natural (ψ k) (Functor.whiskerLeft a.functor (m k)))
    (p : ∀ k, Z k ⟶ Z k)
    (hp : ∀ k, (ψ k).Natural (ψ k) (Functor.whiskerLeft a.functor (p k)))
    {d} (hd : 0 ≤ d) {f : Sat Y Y d}
    (e : ∀ k, f.append (m k) = book hd (m k ≫ p k))
    {d₀ : T} (hn : 0 ≤ d₀) (fee : d ≤ a.lin d₀) :
    Theta.Plays a θ θ d₀ f := by
  refine ⟨fee, respects_cover hy hy h hm fun k => ?_⟩
  rw [← Sat.trunc_append,e k]
  have t : Theta.Plays a θ (ψ k) 0 (Sat.ofNat (m k ≫ p k)) := by
    rw [Theta.Plays.ofNat_iff,Functor.whiskerLeft_comp]
    exact (hm k).comp (hp k)
  exact ((t.mono hn).relax hd fee).respects

omit [LinearOrder I] [IsOrderedAddMonoid D] [IsDirectedOrder D] in
lemma pull_cover {L : Type} {Y : Sh I U (Obj P)} {Z : L → Sh I U (Obj P)}
    {m : ∀ l, Y ⟶ Z l} {g : _root_.Filter U} {f : _root_.Filter L} {k : K → L}
    {f₀ : _root_.Filter K} [f₀.NeBot]
    (ha : Filter.Tendsto a ρ.high g) (hk : Filter.Tendsto k f₀ f)
    (h : ∀ᶠ t in g, ∀ᶠ l in f, IsSplitMono ((Γmap (m l)).app t)) :
    AssemblyCover ρ (fun i => Functor.whiskerLeft a.functor (m (k i))) :=
  (ha.eventually h).mono fun _ h₀ => (hk.eventually h₀).exists

end Cover

variable {C : Context} {R : Ray C.R.W.arch} {s : Finset ℝ}
  (h : C.Covers R.G s) {bi : Bool}
  {e : Crossing (h.wx lamp)} {f : (h.wx lamp).Depth}
  {w : ℕ × Cab R.t → Wrd ↥s} {ps : List (Cut (h.wx lamp).T)}
  {d₀ : NT lamp s}

abbrev Mobile (a : (h.wx lamp).Tray) {F : Flavor (ℕ × Cab R.t)}
    (d : Dial (R.shaft bi) e F a.w a.ps) : Prop :=
  (h.flame bi a.w a.ps).Natural (h.flame bi a.w a.ps) (h.onMap d.phase)

lemma mobile (a : (h.wx lamp).Tray) {F : Flavor (ℕ × Cab R.t)}
    (d : Dial (R.shaft bi) e F a.w a.ps)
    (lit : ∀ (t : NT lamp s) {X} (r : Sample ((h.ink lamp).tray a) (h.tm lamp t) X) (p),
      ((R.shaft bi).pm C s).Pulse F.dynamic
        (r.send r ((Γmap (signal ((h.ink lamp).tray a) e.x e.y F)).app (h.tm lamp t))) p →
        (h.jet bi).Equivar p ((h.fiber bi).edge (h.perform a rfl r)) ((h.fiber bi).edge (h.perform a rfl r))) :
    Mobile h a d := by
  have pm := h.screenPM (h.lampPaint bi) (x := a) d.clean
  refine Theta.natural_high pm pm ((h.panelPM (x := a) d.clean).repr_high.mono ?_)
  intro t ht
  obtain ⟨X,⟨r⟩⟩ := RepBy.exists_repBy ht
  let s' : RepAt (h.pane bi a.w a.ps) t _ := r.viaTxn ((R.shaft bi).softTxn h.zone a.w a.ps)
  refine ⟨_,_,s',s',?_⟩
  have eq : (h.flame bi a.w a.ps).act s' = (h.fiber bi).edge (h.perform a (d:=t) rfl r) :=
    h.flame_act bi rfl r
  rw [eq]
  exact lit t r _ (d.tuned.sounds r)

lemma mobile_stripe {c : ℝ} (hr : Ready (R.shaft bi) e f (.stripe (fun _ => c)))
    (hw : (h.wx lamp).Valid w)
    (a : Marker (h.wx lamp).b.u) (ha : h.TrayOK (e.trayAt w a)) :
    Mobile h (e.trayAt w a) (hr.station hw a) := by
  refine mobile h _ _ ?_
  intro t X r p hp
  rw [show p = _ from hp]
  exact (h.fiber bi).square (h.stripe_action e a hw ha (d:=t) rfl r (grid c))

private lemma exp_clean {W : WX C} {X : Daylit W} (light : W.b.Light) (pm : IsPMat W.rays X)
    (x y : W.I) :
    signal X x y (.exp 0) = tick X x - tick X y := by
  show _ + tint X (fun _ => 0) = _
  rw [tint_zero light pm,add_zero]

private lemma equivar_sub
    {I T : Type} [Finite I] [LinearOrder I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category.{0} P] [Preadditive P]
    {Q : Type*} [Category.{0} Q] [Preadditive Q] {B : Bimod.{0} Q}
    {S : P ⥤ Q} [S.Additive] {X : Sh I T (Obj P)} {t x}
    {r : RepAt X t x} {f g : X ⟶ X} {u}
    (a : B.Equivar (S.map (r.send r ((Γmap f).app t))) u u)
    (b : B.Equivar (S.map (r.send r ((Γmap g).app t))) u u) :
    B.Equivar (S.map (r.send r ((Γmap (f-g)).app t))) u u := by
  have eg : Γmap (f-g) = Γmap f - Γmap g :=
    eq_sub_of_add_eq (by rw [← Γmap_add,sub_add_cancel])
  rw [eg,NatTrans.app_sub,RepBy.send_sub,Functor.map_sub]
  exact Bimod.Square.sub a b

lemma mobile_exp (hr : Ready (R.shaft bi) e f (.exp 0))
    (hw : (h.wx lamp).Valid w)
    (a : Marker (h.wx lamp).b.u) (ha : h.TrayOK (e.trayAt w a)) :
    Mobile h (e.trayAt w a) (hr.station hw a) := by
  refine mobile h _ _ ?_
  intro t X r p hp
  rw [exp_clean (light ..) ((h.ink lamp).trayPM (e.blank_at hw a))] at hp
  refine h.fiber_exp bi _ hp ?_
  exact equivar_sub (S := (h.shine.reindex _).functor)
    (h.tick_action e a hw ha (.inl rfl) (d:=t) rfl r h.shine h.moderate_shine rfl)
    (h.tick_action e a hw ha (.inr rfl) (d:=t) rfl r h.shine h.moderate_shine rfl)

lemma nominal_cover (bi : Bool) (e : Crossing (h.wx lamp)) (hw : (h.wx lamp).Valid w) :
    AssemblyCover (nominalRays lamp s)
      (fun a => h.onMap (mark (h.lampPaint bi) e w (h.mark a))) :=
  pull_cover (h.aligned lamp).high h.mark_far (high_split (R.shaft bi) e hw)

lemma ignite {F : Flavor (ℕ × Cab R.t)} (hr : Ready (R.shaft bi) e f F)
    (hw : (h.wx lamp).Valid w) (sw : Still w) (he : h.CutsOK [e.cut])
    (k : Forced e w ps) (hp : h.CutsOK ps)
    (fee : charge e f ≤ (h.tm lamp).lin d₀)
    (lit : ∀ a, h.TrayOK (e.trayAt w a) → Mobile h (e.trayAt w a) (hr.station hw a)) :
    h.Fire bi d₀ (hr.on hw k) := by
  have ok (a : Marker lamp) : h.CutsOK [(h.mark a).atCut e.x,e.cut] :=
    (h.cutsOK_cons ..).mpr ⟨h.markOK ..,he⟩
  have p : h.Fire bi d₀ (hr.edge hw) :=
    plays_cover (h.screenPM _ (e.blank hw))
      (nominal_cover h bi e hw)
      (fun a => h.flame_res bi w he (ok a) _)
      (fun a => (hr.station hw (h.mark a)).phase)
      (fun a => lit _ ⟨sw,ok a⟩)
      hr.charge_nonneg (fun _ => hr.performed hw _)
      (nominal_pay h _ (hr.charge_nonneg.trans fee)) fee
  exact p.after_descend he hp _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
