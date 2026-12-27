module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Enlarge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Laurent
open Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}


/-- Increase closed poles (even non-integral ones) supported on t. -/
structure Increase (s t : Finset V) (a b : Pole V) : Prop where
  closed : ∀ v : t, v.val ∉ s
  le : Covers s b a
  eq : ∀ v ∉ s, v ∉ t → a v = b v

variable {s t : Finset V} {a b : Pole V}

lemma Increase.enlarge (e : Increase s t a b) :
    Enlargement s s a b := ⟨subset_rfl,e.le⟩

abbrev gains (X : Wide V C) (t : Finset V) (a b : Pole V) : DSeq C :=
  sigma fun v : t => core ((X.band v).B (-b v) (-a v))

namespace Model

section

variable {X : Wide V C} {c : X.Coords}
  (M : Model c s a) (N : Model c s b) (F : X.Frame)
  (e : Increase s t a b)

@[reassoc] lemma short_read {v} (hv : v ∉ s) {k l} (hk : k ≤ -a v)
    (hl : l ≤ -a v) : M.read hv l hk = 0 :=
  M.embed_ext fun _ g => by
    rw [M.embed_read,X.short_read _ _ _ (hl.trans (neg_le_neg (g hv)))]
    simp

def readGains : N.Γ ⟶ gains X t a b :=
  σlift fun v => N.read (e.closed v) (-a v) le_rfl

@[reassoc (attr := simp)] lemma readGains_σπ (v : t) :
    N.readGains e ≫ σπ _ v = N.read (e.closed v) (-a v) le_rfl :=
  lift_σπ ..

@[reassoc] lemma enlarge_readGains :
    M.enlarge N e.enlarge ≫ N.readGains e = 0 :=
  σπ_ext fun v => by
    rw [Category.assoc,N.readGains_σπ,M.enlarge_read,M.short_read _ _ le_rfl,Limits.zero_comp]

@[reassoc] lemma factor_readGains {D : DSeq C} (f : D ⟶ N.Γ) (hf : f ≫ N.readGains e = 0) :
    f ≫ M.shrink N subset_rfl ≫ M.enlarge N e.enlarge = f :=
  ιCore_ext fun x => by
    rw [← Category.assoc]
    apply M.factor_enlarge
    intro v hv
    by_cases h : v ∈ t
    · rw [← Band.Local.app_eq_zero (N.global_depth _ hv)]
      apply coreMap_injective
      rw [N.global_app _ hv le_rfl, ← N.readGains_σπ e ⟨v,h⟩]
      rw [Category.assoc, reassoc_of% hf]
      simp
    · rw [e.eq v hv h]
      exact N.global_depth _ hv

def gainPole (b : Pole V) (v : V) : Pole V :=
  anchor (fill s a M.H) v (-b v)

include e in
lemma gainBump (v : t) : Bump v.val (fill s a M.H) (M.gainPole b v) := by
  refine ⟨anchor.le le_rfl ?_,fun h => (anchor.away h).symm⟩
  rw [fill_notMem _ _ _ (e.closed v)]
  exact neg_le_neg (e.le (e.closed v))

include e in
lemma gainHigh (v : t) : X.High (M.gainPole b v) :=
  M.high.mono (M.gainBump e v).le

include e in
lemma gainCovers (v : t) : Covers s b (M.gainPole b v) := by
  intro w hw
  by_cases h : w = v
  · simp [h,gainPole]
  · rw [gainPole,anchor.away h,fill_notMem _ _ _ hw]
    exact e.le hw

def gainLift (v : t) :
    (X.band v).B (-b v) (-a v) ⟶ X.E (M.gainPole b v) :=
  (F.bump' M.high (M.gainBump e v) (anchor.depth ..)
    (by rw [fill_notMem _ _ _ (e.closed v)])).s

def liftGains : gains X t a b ⟶ N.Γ :=
  σdesc fun v =>
    coreMap (M.gainLift F e v) ≫ N.embed (M.gainHigh e v) (M.gainCovers e v)

@[reassoc] lemma σι_liftGains (v : t) :
    σι _ v ≫ M.liftGains N F e =
    coreMap (M.gainLift F e v) ≫ N.embed (M.gainHigh e v) (M.gainCovers e v) :=
  σι_desc ..

@[reassoc] lemma lift_readGains :
    M.liftGains N F e ≫ N.readGains e = 𝟙 _ :=
  σι_ext fun v => σπ_ext fun w => by
    rw [Category.assoc,Category.assoc,N.readGains_σπ,M.σι_liftGains_assoc,N.embed_read,
      coreMap_comp,Category.comp_id]
    by_cases h : w = v
    · subst w
      rw [gainLift,Splitting.s_p]
      simp
    · rw [σι_σπ_ne _ (Ne.symm h),X.short_read]
      · simp
      · rw [gainPole,anchor.away (mt Subtype.ext h),fill_notMem _ _ _ (e.closed w)]

def increaseΓSES :
    Splitting (M.enlarge N e.enlarge) (N.readGains e) :=
  Splitting.adjust (M.shrink N subset_rfl) (M.liftGains N F e)
    (M.enlarge_shrink ..) (M.lift_readGains ..) (M.enlarge_readGains N e)
    fun f h => ⟨f ≫ M.shrink N subset_rfl, by rw [Category.assoc,M.factor_readGains N e f h]⟩

lemma increaseΓSES_s : (M.increaseΓSES N F e).s = M.liftGains N F e := by rfl

lemma increaseΓSES_r :
    (M.increaseΓSES N F e).r =
    (𝟙 _ - N.readGains e ≫ (M.increaseΓSES N F e).s) ≫ M.shrink N subset_rfl := by rfl


lemma increase_enlarge_fringe :
    (M.enlarge N e.enlarge).Fringe M.H :=
  M.enlarge_fringe _ _ le_rfl (fun _ h g => (g h).elim)

lemma readGains_drop :
    (N.readGains e).Drop 0 :=
  fun _ x _ => by norm_cast; exact sub_nonpos.mpr (N.Γ_nonpos x)

lemma increaseΓSES_s_fringe :
    (M.increaseΓSES N F e).s.Fringe M.H := by
  rw [M.increaseΓSES_s,liftGains]
  refine .σdesc fun v => (coreMap_drop _).fringe.comp
    (N.embed_fringe _ _ M.pos (fun w hw => ?_))
  have h : w ≠ v := by rintro rfl; exact e.closed v hw
  rw [gainPole,anchor.away h,fill_mem _ _ _ hw]

lemma increaseΓSES_r_fringe :
    (M.increaseΓSES N F e).r.Fringe (max M.H N.H) := by
  rw [M.increaseΓSES_r]
  exact (DSeq.Hom.Fringe.id.sub ((N.readGains_drop e).fringe.comp
    ((M.increaseΓSES_s_fringe N F e).mono (le_max_left ..)))).comp
    ((M.shrink_fringe N _).mono (le_max_right ..))


@[reassoc] lemma enlarge_incl (h : Enlargement s s a b) :
    M.enlarge N h ≫ N.incl = M.incl :=
  σπ_ext (by simp)

include e in
@[reassoc] lemma increase_proj :
    M.proj ≫ M.sec ≫ N.proj = N.proj :=
  M.factor_proj _ (by rw [← M.enlarge_incl N e.enlarge]; simp)

/-- Boundary, lifting gains to meromorphic sections, then quotienting. -/
def gainsIn : gains X t a b ⟶ M.Y :=
  (M.increaseΓSES N F e).s ≫ N.incl ≫ M.proj

@[reassoc] lemma read_gainsIn :
    N.readGains e ≫ M.gainsIn N F e = N.incl ≫ M.proj := by
  simpa [gainsIn,M.enlarge_incl_assoc] using (M.increaseΓSES N F e).out (N.incl ≫ M.proj)

@[reassoc] lemma proj_ret_gains :
    M.proj ≫ M.sec ≫ N.ret ≫ N.readGains e = N.ret ≫ N.readGains e :=
  M.factor_proj _ (by
    rw [← M.enlarge_incl N e.enlarge,Category.assoc,N.incl_ret_assoc,M.enlarge_readGains])

def increaseYSES :
    Splitting (M.gainsIn N F e) (M.sec ≫ N.proj) where
  r := M.sec ≫ N.ret ≫ N.readGains e
  s := N.sec ≫ M.proj
  zero := by simp [gainsIn,M.increase_proj N e]
  i_r := by
    rw [gainsIn,Category.assoc,Category.assoc,M.proj_ret_gains,N.incl_ret_assoc,
      (M.increaseΓSES N F e).s_p]
  s_p := by rw [Category.assoc,M.increase_proj N e,N.sec_proj]
  total := by
    rw [Category.assoc,Category.assoc,M.read_gainsIn,Category.assoc,← Preadditive.comp_add,
      N.splitting.out M.proj,M.sec_proj]

lemma gainsIn_drop :
    (M.gainsIn N F e).Drop 0 :=
  fun y _ _ => by norm_cast; exact sub_nonpos.mpr (M.Y_nonneg y)

lemma increaseYSES_r_fringe :
    (M.increaseYSES N F e).r.Fringe (max M.H N.H) :=
  (M.sec_fringe.mono (le_max_left ..)).comp
    ((N.ret_fringe.mono (le_max_right ..)).comp (N.readGains_drop e).fringe)

lemma increaseYSES_s_fringe :
    (M.increaseYSES N F e).s.Fringe (max M.H N.H) :=
  (N.sec_fringe.mono (le_max_right ..)).comp (M.proj_fringe.mono (le_max_left ..))

end

namespace Tame
variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s t : I → Finset V} {a b : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)}
  {N : ∀ i, Model (c i) (s i) (b i)}
  (hM : Tame T h u M) (hN : Tame T h u N)
  {F : ∀ i, (X i).Frame} (hF : Frame.Tame T h u F)
  (mt : SmallSet h u t)
  (e : ∀ i, Increase (s i) (t i) (a i) (b i))
include hM hN
include mt
lemma readGains :
    DSeq.Tame T u (fun i => (N i).readGains (e i)) := by
  let r : (Σ i, t i) → I := Sigma.fst
  have x := hM.reindex r
  have y := hN.reindex r
  exact .σlift mt.natCard hN.Γ (y.read mt.joint (y.ma.eval _).neg (x.ma.eval _).neg _ _)

include hF
lemma liftGains :
    DSeq.Tame T u (fun i => (M i).liftGains (N i) (F i) (e i)) := by
  let r : (Σ i, t i) → I := Sigma.fst
  let v : (Σ i, t i) → V := fun x => x.2
  have x := hM.reindex r
  have y := hN.reindex r
  have mv := mt.joint
  have k := (y.ma.eval v).neg
  have p := x.fill x.mH
  have q := p.anchor mv k
  refine .σdesc mt.natCard hN.Γ ?_
  refine DSeq.Tame.comp ?_ (y.embed q _ _)
  refine .coreMap ((x.obj.here.band mv).B k (x.ma.eval v).neg)
    (x.obj.here.E q (fun i => (M _).gainHigh (e _) i.2)) ?_
  exact ((hF.reindex r).here.bump' mv p q _ _ _ _).s


lemma increaseΓSES :
    Splitting.LiteralTame T u (fun i => (M i).increaseΓSES (N i) (F i) (e i)) := by
  have p := hM.readGains hN mt e
  have q := hM.liftGains hN hF mt e
  exact ⟨hM.enlarge hN _,p,
    ((DSeq.Tame.id hN.Γ).sub (p.comp q)).comp (hM.shrink hN _),q⟩

lemma increaseYSES :
    Splitting.LiteralTame T u (fun i => (M i).increaseYSES (N i) (F i) (e i)) where
  incl := (hM.increaseΓSES hN hF mt e).s.comp (hN.incl.comp hM.proj)
  proj := hM.sec.comp hN.proj
  r := hM.sec.comp (hN.ret.comp (hM.readGains hN mt e))
  s := hN.sec.comp hM.proj

end Tame
end Model
end BSD.P4.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
