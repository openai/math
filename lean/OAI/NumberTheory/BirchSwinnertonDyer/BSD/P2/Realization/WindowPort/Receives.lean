module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PMarker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TowerStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeHigh

/-! # Slot tests and extension to towers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.P2.Realization.WindowPort
open SharedCat QSlot TowerEnd P3 Marker Jump
open scoped Cut NNReal ERankMetric

variable {R : Realization} [R.World] {p : Nat.Primes} {n : ℕ} {x : ℝ}
  {I : Type} [Finite I] [LinearOrder I] {i : I}
  {L S : Type*}
  [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [HasOrdinary L]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
local notation "T" => Twist I L S
section
variable
  {M : Type*} [Category* M] [Abelian M]
  {X : Sh I (Twist I L S) M}
  {C : Type*} [Category* C] [Abelian C] [LengthInf C]
  (D : R.WindowPort p x X [window p i 1])
  (P : M ⥤ C) [P.Additive]
  {d : ℝ≥0}

abbrev Measure (_D : R.WindowPort p x X [window p i 1]) (P : M ⥤ C)
    (d : ℝ≥0) (t : T) : C :=
  P.obj ((P2.Γ (QSlot X [window p i d])).obj t)

def symbols (d : ℝ≥0) (t : T) : Ops Qbar (End (D.Measure P d t)) :=
  D.ops.map (probe P _ (window_live X p i d) t)

omit [LinearOrder I] [LengthInf C] in
lemma symbols_eval (d : ℝ≥0) (t : T) (f) :
    (D.symbols P d t).eval f =
      probe P _ (window_live X p i d) t (D.pFan ((R.pMarker p x).eval f)) := by
  simp only [symbols,ops,Ops.eval_map,RingHom.comp_apply]

/-- Success receiving all endpoint tests. -/
def Receives (H : WindowHub p) (n : ℕ) (t : T) : Prop :=
  ∀ (d : ℝ≥0) (q : Endpt p d),
    H.Score n q (D.symbols P d t)
      (P.map ((Γmap (shrink X (q.cut_le i))).app t))


variable {D P}
  {H : WindowHub p}

omit [LinearOrder I] [Abelian C] [LengthInf C] [P.Additive] in
lemma full_shrink (t : T) :
    P.map ((Γmap (shrink X ((Endpt.full (p := p) (d := d)).cut_le i))).app t) = 𝟙 _ := by
  have e : shrink X ((Endpt.full (p := p) (d := d)).cut_le i) = 𝟙 _ :=
    res_self ..
  rw [e]
  exact ((sections I _ ⋙ P).map_id _)

omit [LinearOrder I] in
lemma receives_detects (h : ∀ t, D.Receives P H n t) :
    letI := rank P X [window p i 1]
    H.Detects D.ops := by
  let := rank P X [window p i 1]
  apply (tendsto_rank_iff P ..).mpr
  intro m t
  suffices ∀ l, Tendsto (fun f => probe P (level [window p i 1] m) l t (D.ops.eval f)) H.vanishing
      (𝓝 (probe P _ l t 0)) from this _
  rw [level_window]
  intro l
  rw [_root_.map_zero]
  have e := h t m .full
  rw [full_shrink] at e
  simpa only [WindowHub.Detects,symbols,Ops.eval_map] using! e.detects


omit [Finite I] [LinearOrder I] [HasOrdinary L] in
private lemma inc_zero_iff {a b c : Cut T}
    (e : b+c = a) (le : b ≤ a) (hc : Reg X c)
    (f : QSlot X [a] ⟶ QSlot X [a]) :
    (∀ t, inc (QSlot X [a]) c t ≫ f.app t = 0) ↔ f ≫ shrink X le = 0 := by
  constructor
  · intro h
    apply NatTrans.ext
    funext t
    have := hc.mono_tailTo e.ge e.le (x := t) le_rfl le_rfl
    rw [NatTrans.comp_app, zero_app, ← cancel_mono ((tailTo X b c a e.ge).app t _ le_rfl),
      Category.assoc,shrink_tailTo,← f.naturality,zero_comp]
    have h' (z : T) (hz : z = t + c.val - c.val) (le : z ≤ t + c.val) :
        (QSlot X [a]).map (homOfLE le) ≫ f.app (t+c.val) = 0 := by
      subst z
      exact h (t+c.val)
    exact h' t (add_sub_cancel_right ..).symm _
  · intro h t
    unfold inc
    rw [f.naturality,← shrink_tailTo X le e.ge _ _ (sub_add_cancel ..).le,← Category.assoc,
      ← NatTrans.comp_app,h,zero_app,zero_comp]


section
variable
  (faith : ∀ {u v}, Regular X u → Regular X v →
    ∀ {f g : QSlot X u ⟶ QSlot X v},
      (∀ t, P.map ((Γmap f).app t) = P.map ((Γmap g).app t)) → f = g)
  (reg : ∀ d (q : Endpt p d), Regular X [q.cut i])
include faith reg

section
omit [LinearOrder I] [LengthInf C]
attribute [local instance] TowerEnd.add_sections in
private lemma vanishes_iff (q : Endpt p d)
    (a : TowerEnd X [window p i 1]) :
    (∀ t, (probe P _ (window_live X p i d) t a).coeHom ≫
      P.map ((Γmap (shrink X (q.cut_le i))).app t) = 0) ↔
      (slot _ (window_live X p i d) a).coeHom ≫ shrink X (q.cut_le i) = 0 := by
  let g := (slot _ (window_live X p i d) a).coeHom
  let k := shrink X (q.cut_le i)
  have f (t) : ((probe P _ (window_live X p i d) t a).coeHom ≫ P.map ((Γmap k).app t) = 0)
      ↔ P.map ((Γmap (g ≫ k)).app t) = P.map ((Γmap (0 : _ ⟶ _)).app t) := by
    rw [show (Γmap (g ≫ k)).app t = (Γmap g).app t ≫ (Γmap k).app t from (sections I _).map_comp _ _,
      show (Γmap (0 : QSlot X [window p i d] ⟶ QSlot X [q.cut i])).app t = 0 from
        (sections I M).map_zero ((QSlot X [window p i d]).obj t) ((QSlot X [q.cut i]).obj t),
      P.map_comp, P.map_zero]; rfl
  rw [forall_congr' f]
  exact ⟨faith (reg d .full) (reg d q),
    fun e => by change g ≫ k = 0 at e; rw [e]; intro; rfl⟩


private lemma place_iff (s : TopologicalSpace.Clopens (PhasePlace p))
    (a : TowerEnd X [window p i 1]) :
    (∀ t, inc (QSlot X [window p i d]) (wsector s i d) t ≫
        (slot _ (window_live X p i d) a).app t = 0) ↔
    (∀ t, (probe P _ (window_live X p i d) t a).coeHom ≫
      P.map ((Γmap (shrink X ((Endpt.sector (d := d) sᶜ).cut_le i))).app t) = 0) := by
  rw [vanishes_iff faith reg]
  exact inc_zero_iff (by rw [add_comm]; exact wsector_add_compl ..)
    _ (regular_singleton.mp (reg d (.sector s))) _

private lemma full_iff (a : TowerEnd X [window p i 1]) :
    slot _ (window_live X p i d) a = 0 ↔
    (∀ t, (probe P _ (window_live X p i d) t a).coeHom ≫
      P.map ((Γmap (shrink X ((Endpt.full (p := p) (d := d)).cut_le i))).app t) = 0) := by
  rw [vanishes_iff faith reg, show shrink X ((Endpt.full (p := p) (d := d)).cut_le i) = 𝟙 _ from res_self ..]
  erw [Category.comp_id]
  rfl


end
omit [LinearOrder I] in
private lemma criterion {A : WindowActions p (TowerEnd X [window p i 1])}
    (cont : letI := rank P X [window p i 1]; ∀ d t, Continuous (probe P _ (window_live X p i d) t))
    (marker : A.marker = D.ops)
    (rep : letI := rank P X [window p i 1]; H.Rep A) :
    (∀ t, D.Receives P H n t) ↔ A.TowerStamp n P := by
  let := rank P X [window p i 1]
  obtain ⟨φ,hφ,rfl⟩ := rep
  have iff (t : T) (e) (q : Endpt p e) := WindowHub.score_iff (n := n) (H := H) (O := D.symbols P e t) (q := q)
    (a := P.map ((Γmap (shrink X (q.cut_le i))).app t))
    ((probe P _ (window_live X p i e) t).comp φ)
    ((cont _ _).comp hφ) (by rw [symbols, ← marker]; rfl)
  have stamp (e) : ((H.acts.map φ).map (slot _ (window_live X p i e))).Stamp n e ↔
      ∀ g, Vanish H.acts n e g → slot _ (window_live X p i e) (φ g) = 0 :=
    stamp_iff_vanish H.acts ((slot _ (window_live X p i e)).comp φ)

  constructor
  · intro h
    have ht (t e q) := (iff t e q).mp (h t e q)
    refine ⟨fun e => (stamp e).mpr fun g v => (full_iff faith reg _).mpr fun t => ?_,
      fun e s => (place_iff faith reg s _).mpr fun t => ?_,?_⟩
    · have := ht t e .full _ _ (.full v)
      rw [_root_.map_zero,End.coeHom_zero,zero_kerLE] at this
      exact this
    · have := ht t e _ _ _ (.place s)
      rw [_root_.map_zero,End.coeHom_zero,zero_kerLE] at this
      exact this
    · intro hn d e he a B hb t
      have := ht t d _ _ _ (.rebound hn he a B hb)
      rw [RingHom.comp_apply,map_mul φ] at this
      exact this

  · intro h t d q
    apply (iff t d q).mpr
    intro f g test
    cases test with
    | full v =>
      rw [_root_.map_zero,End.coeHom_zero,zero_kerLE]
      exact (full_iff faith reg _).mp ((stamp d).mp (h.stamp_window d) _ v) t
    | place s =>
      rw [_root_.map_zero,End.coeHom_zero,zero_kerLE]
      exact (place_iff faith reg s _).mp (h.place_window d s) t
    | rebound hn he a B hb =>
      rw [RingHom.comp_apply,map_mul φ]
      exact h.rebound hn he a B hb t

end

abbrev inspect (X : Sh I T M) (P : M ⥤ C) (a : Cut T) :=
  P2.Γ (QSlot X [a]) ⋙ P

private def reduce (X : Sh I T M) (P : M ⥤ C) (i : I) (q : Endpt p d) :
    inspect X P (window p i d) ⟶ inspect X P (q.cut i) :=
  Functor.whiskerRight (Γmap (shrink X (q.cut_le i))) P

omit [LinearOrder I]

omit [LengthInf C] in
private lemma upwards {s t : T} (h : s ⟶ t) :
    WindowHub.EvalHom (D.symbols P d s) (D.symbols P d t)
      ((inspect X P (window p i d)).map h) := by
  intro f
  rw [symbols_eval,symbols_eval]
  exact (Functor.whiskerRight (Γmap _) P).naturality h |>.symm


private lemma piece {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {s t z : U} {a b c k : Cut U} {q : Endpt p d}
    (e : s + a.val = z) (e' : z + b.val = t)
    {F G : U ⥤ C} (A : F ⟶ G)
    (h₀ : CartSq F (a+c) k) (h₁ : CartSq G c b)
    (hk : F.map (stepR z c ≫ stepR _ k) = 0)
    (O : ∀ v, Ops Qbar (End (F.obj v)))
    (up : ∀ {u v} (f : u ⟶ v), WindowHub.EvalHom (O u) (O v) (F.map f))
    (hs : H.Score n q (O s) (A.app s)) (ht : H.Score n q (O t) (A.app t)) :
    H.Score n q (O z) (A.app z) := by
  subst t
  let u : s ⟶ z + c.val := by rw [← e]; exact stepR s a ≫ stepR _ c
  let v := stepR s k
  let w := stepR (z + c.val) k
  have e₀ : s + (a+c).val = z + c.val := by rw [← e,add_assoc]; rfl
  let w' : s + k.val ⟶ z + c.val + k.val := by rw [← e₀]; exact stepL _ (a+c) _
  have pull : IsPullback (F.map u) (F.map v) (F.map w) (F.map w') :=
    h₀.at' e₀ rfl rfl ..
  have comm : F.map (stepR z c) ≫ F.map w = 0 ≫ F.map w' := by
    rw [← F.map_comp,zero_comp]
    exact hk
  let f := pull.lift _ _ comm
  have α : f ≫ F.map u = F.map (stepR z c) := pull.lift_fst ..
  have β : f ≫ F.map v = 0 := pull.lift_snd ..
  refine WindowHub.Score.binary (a₁ := A.app s) (a₂ := A.app _) f (F.map (stepR z b)) ?_ (up _) ?_ hs ht
  · intro g
    apply pull.hom_ext
    · simp only [Category.assoc, α]
      rw [up u g, ← Category.assoc, α]
      exact up _ g
    · simp only [Category.assoc, β, comp_zero]
      rw [up v g, ← Category.assoc, β, zero_comp]
  · intro _ x hx hx'
    apply (h₁ z).hom_ext
    · rw [Category.assoc,← A.naturality,← α,Category.assoc,A.naturality,
        ← Category.assoc,← Category.assoc,Category.assoc x f (A.app _), hx,zero_comp,zero_comp]
    · rw [Category.assoc,← A.naturality,hx',zero_comp]

attribute [local instance] TowerEnd.add_sections in
/-- Glue profiles by two transverse rectangles, using the lower tested
profile and upper tested profile on complementary pieces. -/
theorem Receives.patch {s t z : T} (a b : Cut T)
    (e : s + a.val = z) (e' : z + b.val = t)
    (h : ∀ d (q : Endpt p d), ∃ c k : Cut T,
      window p i d ≤ c + k ∧
      CartSq (inspect X P (window p i d)) (a + c) k ∧
      CartSq (inspect X P (q.cut i)) c b)
    (hs : D.Receives P H n s) (ht : D.Receives P H n t) :
    D.Receives P H n z := by
  intro d q
  obtain ⟨c,k,hd,h₀,h₁⟩ := h d q
  refine piece e e' (reduce X P i q) h₀ h₁ ?_ (D.symbols P d)
    (fun _ => upwards _) (hs d q) (ht d q)
  change P.map ((sections I _).map _) = _
  have le : z + (window (P := L) (S := S) p i d).val ≤ z + c.val + k.val := by
    rw [add_assoc]
    exact add_le_add (le_refl z) hd
  rw [(killed _ List.mem_cons_self).eq_zero _ le,Functor.map_zero,P.map_zero]

open scoped ENNReal

/-- Approximation from above losing little to a kernel. -/
theorem Receives.approx {s : T}
    (h : ∀ d (q : Endpt p d) (ε : ℝ≥0∞), 0 < ε →
      ∃ t, ∃ g : s ⟶ t,
        elen (kernel ((inspect X P (q.cut i)).map g)) < ε ∧
        D.Receives P H n t) :
    D.Receives P H n s := by
  intro d q
  refine WindowHub.Score.approx fun ε hε => ?_
  obtain ⟨t,g,lt,ht⟩ := h d q ε hε
  exact ⟨_,_,_,_,_,_,upwards g,((reduce X P i q).naturality g).symm,lt,ht d q⟩

end

section

variable
  {M : Type*} [Category* M] [Preadditive M]
  {X : Sh I (Twist I L S) (Obj M)}
  {C : Type*} [Category* C] [Abelian C] [LengthInf C]
  (D : R.WindowPort p x X [window p i 1])
  (P : Obj M ⥤ C) [P.Additive]
variable {D P} {H : WindowHub p}
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {r : RayData I W (Twist I L S)}
  (S₀ : Setting r P X)
  (reg : ∀ d (q : Endpt p d), Regular X [q.cut i])
include S₀ reg

omit S₀ in
lemma receives_iff_stamp {A} (b : Broadcast r P H D A) :
    (∀ t, D.Receives P H n t) ↔ A.TowerStamp n P := by
  have h := b.setting
  have := h.full
  exact criterion
    (fun hu hv _ _ e => h.measures.hom_ext (h.mat hu) (h.mat hv) (Eventually.of_forall e))
    reg (fun d t => h.continuous_probe (reg d .full) _ _) b.marker b.rep

/-- Successful window tests give the full broadcast on the tower. -/
theorem exists_of_receives [Length.Complete (LengthInf.Fin C)]
    (h : ∀ t, D.Receives P H n t) :
    ∃ A, Broadcast r P H D A ∧ A.TowerStamp n P := by
  let := rank P X [window p i 1]
  have r₁ : Regular X [window p i 1] := reg 1 .full
  have := S₀.t2 r₁
  have := S₀.complete r₁
  obtain ⟨A,rep,e⟩ := (receives_detects h).exists_rep D.laws
  have b : Broadcast r P H D A := ⟨S₀,r₁,rep,e⟩
  exact ⟨A,b,(receives_iff_stamp reg b).mp h⟩


end

end BSD.P2.Realization.WindowPort

end OAI.NumberTheory.BirchSwinnertonDyer
