module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Tide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Load
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops

/-!
# Soundings of global arrows at a placement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}


open Motion SharedCat Log

variable {s : Region W} (i : Place)

abbrev coast (X : (s.pm false).Cat) := (frame X).pull (berth i)

section
variable {X Y Z : (s.pm false).Cat}

/-- The pointwise finite arrow. -/
def sound (f : X ⟶ Y) : QMat (coast i X) (coast i Y) :=
  (view f).pull (berth i)

lemma sound_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    sound i (f ≫ g) = sound i g * sound i f := by
  rw [sound, view_comp, QMat.pull_mul]; rfl

lemma sound_add (f g : X ⟶ Y) :
    sound i (f + g) = sound i f + sound i g := by
  rw [sound, view_add, QMat.pull_add]; rfl

lemma sound_sub (f g : X ⟶ Y) :
    sound i (f - g) = sound i f - sound i g := by
  rw [sound, view_sub, QMat.pull_sub]; rfl

lemma sound_id_left (f : X ⟶ Y) : sound i (𝟙 Y) * sound i f = sound i f := by
  rw [← sound_comp,Category.comp_id]

lemma sound_id_right (f : X ⟶ Y) : sound i f * sound i (𝟙 X) = sound i f := by
  rw [← sound_comp,Category.id_comp]

lemma sound_support (f : X ⟶ Y) : (sound i f).Supported s.S :=
  (view_support _).pull _

end

section
variable {X Y : PCat s.stage} {f : X ⟶ Y}

lemma sound_read (hf : Forward f) :
    (sound i (s.read hf)).Represents
      (compress (pointMat ((PCat.point _ i).map f))) :=
  (view_rep (s := s) (s.stage.Pos.cutRep _ _ _ _)).pull _

variable {a b : Slope}
  {A : Cargo W ⟨X.l i,a⟩ ⟨Y.l i,b⟩}

lemma sound_loaded (hf : Forward f)
    (h : Loaded ((PCat.point _ i).map f) A) :
    sound i (s.read hf) = A.fin :=
  (sound_read i hf).unique h.fin

lemma sound_loaded_id {A : Cargo W ⟨X.l i,a⟩ ⟨X.l i,b⟩}
    (h : Loaded (𝟙 ((PCat.point _ i).obj X)) A) :
    sound i (𝟙 (s.soft X)) = A.fin := by
  rw [← (PCat.point _ i).map_id X] at h
  exact sound_loaded i (Forward.id X) h

end

namespace Chamber

variable {D : Chamber W Place.cost} {s t z : Scope}
  {X Y : ((D.region s).pm false).Cat}

def Edged (X : ((D.region s).pm false).Cat) : Prop :=
  ∀ a x y, Nail (sconst (D.p s a.1)) (X.e a x y)

omit [Linear ℝ C] [CostCat C] [CostLinear ℝ C] in
lemma nail_const {p x : End W} (h : Nail p x) : Nail (sconst p) (sconst x) :=
  ⟨by rw [← sconst_mul,h.left], by rw [← sconst_mul,h.right]⟩

lemma edged_soft {X : PCat (D.base s)} (hx : Nailed (D.p s) X) :
    Edged ((D.region s).soft X) :=
  fun a _ _ => nail_const (hx a.1 _ _)

lemma edged_vac (D : Chamber W Place.cost) (s) : Edged (D.vac s).softD :=
  fun a _ _ => nail_const ⟨D.idem s a.1, D.idem s a.1⟩

lemma Edged.tensor (j : Split s t z) {Y : ((D.region t).pm false).Cat}
    (hx : Edged X) (hy : Edged Y) :
    Edged ((D.joint j).k.obj X Y) := by
  intro a x y
  have e : D.p z a.1 = D.p s a.1 * D.p t a.1 := by
    rw [← D.union,j.union]
  rw [e,sconst_mul]
  refine Nail.mul (hx ..) (hy ..) ?_ ?_
  · exact Formal.support_commute (D.joint j).comm (X.good.mem _ _ _)
      ((Formal.const_mem_support _).mpr (D.mem ..))
  · exact Formal.support_commute (D.joint j.swap).comm (Y.good.mem _ _ _)
      ((Formal.const_mem_support _).mpr (D.mem ..))

private def rim (g : Proj.Rep X Y) : Proj.Rep X Y :=
  (.comp (.comp (.id X) g) (.id Y))

private lemma rim_arrow (g : Proj.Rep X Y) : (rim g).arrow = g.arrow := by
  rw [rim, ← Proj.Rep.arrow_comp_arrow, ← Proj.Rep.arrow_comp_arrow]
  change (𝟙 X ≫ g.arrow) ≫ 𝟙 Y = g.arrow
  simp

private lemma rim_nail (hx : Edged X) (hy : Edged Y)
    (g : Proj.Rep X Y) (a x y) :
    Nail (sconst (D.p s a.1)) ((rim g).mat a x y) := by
  change Nail _ ((Y.e a * (g.mat a * X.e a)) x y)
  constructor
  · rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← mul_assoc, (hy ..).left]
  · rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_assoc, (hx ..).right]

private lemma entries (g : Proj.Rep X Y)
    (h : ∀ a x y, Nail (sconst (D.p s a.1)) (g.mat a x y)) :
    QMat.Entries (D.rel s i) (g.mat.pull (i,·)) := by
  intro a x y n
  refine D.mem_rel_of_mask (g.good.mem (i,a) x y n) ?_ ?_
  · simpa only [sconst_mul_apply] using! congrFun (h (i,a) x y).left n
  · simpa only [mul_sconst_apply] using! congrFun (h (i,a) x y).right n

lemma sound_rel (f : X ⟶ Y) (hx : Edged X) (hy : Edged Y) :
    (sound i f).Supported (D.rel s i) := by
  induction f using Proj.Hom.induction with | _ g =>
    rw [← rim_arrow]
    exact ⟨_, (view_rep _).pull _, entries i _ (rim_nail hx hy g)⟩

lemma sound_mellow {f : X ⟶ Y}
    (hf : ((D.region s).pm false).Warm f) (hx : Edged X) (hy : Edged Y) :
    Mellow (D.rel s i) (sound i f) := by
  obtain ⟨a,ha,al,g,rfl⟩ := hf
  induction g using Proj.Hom.induction with
  | _ g =>
    rw [← rim_arrow, PMBase.arrow_time]
    refine ⟨_, (view_rep _).pull _, entries i _ ?_, a,ha,?_⟩
    · intro b x y
      obtain ⟨l,r⟩ := rim_nail hx hy g b x y
      constructor <;> rw [PMBase.translateRep_mat, PMBase.translate_apply]
      · rw [(Formal.time_commute ..).symm.left_comm, l]
      · rw [mul_assoc, r]
    · obtain ⟨b,_,h⟩ := (Ease.of_good ((view_rep (rim g)).pull (berth i)).good).pm
      have h' := PMWeight.mul (PMWeight.time (fun _ => a)) h
      simp only [add_zero] at h'
      exact Ease.of_pm h'

end Chamber

namespace Chamber.Fleet

variable {D : Chamber W Place.cost} {k : ℤ} (F : D.Fleet k)

abbrev atSpire (i : Place) (q : Fresh) := (F.island i q).spire

-- Fleet argument first
variable (i : Place) {s : Scope} {q r t : Fresh}
  {hq : homeF q ⊆ s} {hr : homeF r ⊆ s} {ht : homeF t ⊆ s}
  {n m : ℤ}

lemma sound_native_d (q : Fresh) (n : ℤ) :
    sound i ((D.region _).read (F.go q n (n+1))) = ((F.atSpire i q).d n).fin :=
  sound_loaded i _ ((F.island i q).loaded_d n)

/-- Sounding between extended endpoints. -/
def listen (f : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    CQ W ((F.atSpire i q).l n) ((F.atSpire i r).l m) :=
  sound i f

lemma listenL (f : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    F.listen i (𝟙 ((F.out r hr).X m)) * F.listen i f = F.listen i f :=
  sound_id_left i f

lemma listenR (f : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    F.listen i f * F.listen i (𝟙 ((F.out q hq).X n)) = F.listen i f :=
  sound_id_right i f

lemma sound_pinL (hq : homeF q ⊆ s) (n) :
    F.listen i (𝟙 ((F.out q hq).X n)) =
      ((F.atSpire i q).mask s n).fin * ((F.island i q).pin n).fin :=
  sound_loaded_id (s := D.region s) (X := (D.send hq (F.A q)).X n) i ((F.island i q).load_idL hq n)

lemma sound_pinR (hq : homeF q ⊆ s) (n) :
    F.listen i (𝟙 ((F.out q hq).X n)) =
      ((F.island i q).pin n).fin * ((F.atSpire i q).mask s n).fin :=
  sound_loaded_id (s := D.region s) (X := (D.send hq (F.A q)).X n) i ((F.island i q).load_idR hq n)

lemma sound_dL (hq : homeF q ⊆ s) (n) :
    F.listen i ((F.out q hq).d n (n+1)) =
      ((F.atSpire i q).mask s (n+1)).fin * ((F.atSpire i q).d n).fin :=
  sound_loaded (s := D.region s) i ((F.go q).map (D.extend hq) n (n+1)) ((F.island i q).load_dL hq n)

lemma sound_dR (hq : homeF q ⊆ s) (n) :
    F.listen i ((F.out q hq).d n (n+1)) =
      ((F.atSpire i q).d n).fin * ((F.atSpire i q).mask s n).fin :=
  sound_loaded (s := D.region s) i ((F.go q).map (D.extend hq) n (n+1)) ((F.island i q).load_dR hq n)

lemma mask_proj (q : Fresh) (s : Scope) (n) :
    ((F.atSpire i q).mask s n).fin * ((F.atSpire i q).mask s n).fin =
      ((F.atSpire i q).mask s n).fin :=
  congrArg Cargo.fin ((F.atSpire i q).mask_idem_at s n)

lemma sound_maskL (f : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    ((F.atSpire i r).mask s m).fin * F.listen i f = F.listen i f := by
  rw [← F.listenL i f, F.sound_pinL]
  erw [← QMat.mul_assoc, ← QMat.mul_assoc, mask_proj]

lemma sound_maskR (f : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    F.listen i f * ((F.atSpire i q).mask s n).fin = F.listen i f := by
  rw [← F.listenR i f, F.sound_pinR]
  erw [QMat.mul_assoc, QMat.mul_assoc, mask_proj]

lemma listen_comp {l} (f : (F.out q hq).X n ⟶ (F.out r hr).X m)
    (g : (F.out r hr).X m ⟶ (F.out t ht).X l) :
    F.listen i (f ≫ g) = F.listen i g * F.listen i f :=
  sound_comp i f g

lemma listen_add (f g : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    F.listen i (f+g) = F.listen i f + F.listen i g :=
  sound_add i f g

lemma listen_sub (f g : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    F.listen i (f-g) = F.listen i f - F.listen i g :=
  sound_sub i f g

lemma listen_support (f : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    (F.listen i f).Supported (D.rel s i) :=
  sound_rel i f (edged_soft ((F.nailed q n).extend hq)) (edged_soft ((F.nailed r m).extend hr))

lemma listen_post (f : (F.out q hq).X n ⟶ (F.out r hr).X m) :
    F.listen i (f ≫ (F.out r hr).d m (m+1)) =
      ((F.atSpire i r).d m).fin * F.listen i f := by
  rw [listen_comp,sound_dR,QMat.mul_assoc,sound_maskL]

lemma listen_pre (f : (F.out q hq).X (n+1) ⟶ (F.out r hr).X m) :
    F.listen i ((F.out q hq).d n (n+1) ≫ f) =
      F.listen i f * ((F.atSpire i q).d n).fin := by
  rw [listen_comp,sound_dL,← QMat.mul_assoc,sound_maskR]

/-- Beam carrying a finite partial map exactly. -/
def Hears (f : PMor k (F.out q hq) (F.out r hr))
    (G : Beam (F.atSpire i q) (F.atSpire i r)) : Prop :=
  ∀ n, (G n).fin = F.listen i (f.f n)

namespace Hears
variable {F i} {f g : PMor k (F.out q hq) (F.out r hr)}
  {G H : Beam (F.atSpire i q) (F.atSpire i r)}

lemma comp {g : PMor k (F.out r hr) (F.out t ht)}
    {H : Beam (F.atSpire i r) (F.atSpire i t)}
    (hf : F.Hears i f G) (hg : F.Hears i g H) :
    F.Hears i (f.comp g) (H*G) := by
  intro n
  rw [Beam.mul_apply, Cargo.mul_fin, PMor.comp_f, listen_comp, hf n, hg n]

lemma mask (hf : F.Hears i f G) : (F.atSpire i r).mask s * G = G :=
  Beam.ext fun n => Cargo.fin_injective (by
    rw [Beam.mul_apply,Cargo.mul_fin,hf n,sound_maskL])

lemma works (hf : F.Hears i f G) : Works k s G where
  src := hq
  dst := hr
  support n := by rw [Keeps,hf n]; exact F.listen_support ..
  chain n hn := Cargo.fin_injective (by
    rw [Cargo.mul_fin, Cargo.mul_fin, hf n, hf (n+1), ← listen_post, ← listen_pre,
      f.comm n _ hn])

lemma bounds_post (hf : F.Hears i f G) (hg : F.Hears i g H) (e : f.classOf = g.classOf)
    {P : Beam (F.atSpire i r) (F.atSpire i r)}
    (hp : Works k s P) (hs : ∀ n, (P n).Strong) :
    Bounds False k s (P * (G-H)) := by
  obtain ⟨h⟩ := (PMor.class_eq_iff ..).mp e
  refine ⟨fun n => (P n).fin * F.listen i (h.h.v (n+1) n (by omega)), fun n =>
    ((hs n).mellow (D.rel_closed ..) (hp.support n).fin).mul_right (F.listen_support ..),
    False.elim, fun n hn => ?_⟩
  rw [Beam.mul_apply, Cargo.mul_fin, ← QMat.mul_assoc, ← Cargo.mul_fin _ (P n),
    hp.chain n (by omega), Cargo.mul_fin, QMat.mul_assoc, QMat.mul_assoc,
    ← QMat.mul_add, Beam.sub_apply, Cargo.sub_fin, hf _, hg _, ← listen_sub,
    ← listen_post, ← listen_pre, ← listen_add, h.comm _ _ _ _ _ hn]

lemma of_carries {f : D.Morl k hq hr (F.A q) (F.A r)}
    (hf : Carries (X := F.island i q) (Y := F.island i r) (D.atMorl i f) G)
    (hd : f.Delayed 10) :
    F.Hears i (((F.go q).map (D.extend hq)).transmit ((F.go r).map (D.extend hr))
      (D.base s).Dcut f hd) G := by
  intro n
  rw [Going.transmit, Going.feed_f]
  exact (sound_loaded (s := D.region s) i (GoingMap.ten hd n) (hf n)).symm

end Hears

section
variable {F i} {X : D.PointX} {p : PMor k X X} (S : Seed X p) (M : F.Meet X p i)

lemma Meet.hears (hq : homeF q ⊆ s) (hr : homeF r ⊆ s) :
    F.Hears i (F.cutPost q r hq hr)
      ((F.atSpire i r).mask s * (M.roster S).T (.made q) (.made r)) :=
  .of_carries (M.post_lend S q r hq hr) (D.delayed_lend _ (F.delay q r))

lemma Meet.sound_post (q r : Fresh) (n) :
    sound i (F.sendPost q r n) = ((M.roster S).T (.made q) (.made r) n).fin :=
  sound_loaded i _ (M.post S q r n)
end
end Chamber.Fleet

lemma Mellow.arrange {S : Subalgebra ℝ (End W)}
    {X Y : QShape (point W)} {f : QMat X Y} (hf : Mellow S f)
    (U V : QShape (point W)) (σ : ∀ i, V.sh i → U.sh i → Y.sh i × X.sh i) :
    Mellow S (f.arrange U V σ) := by
  obtain ⟨_,r,e,a,h,d⟩ := hf
  refine ⟨_, r.arrange U V σ, fun i x y => e i (σ i x y).1 (σ i x y).2, a,h, ?_⟩
  unfold Ease
  have t :=
    d.entries (fun i : Σ n, V.sh n × U.sh n => i.1) (fun i => (σ i.1 i.2.1 i.2.2).1)
      (fun i => (σ i.1 i.2.1 i.2.2).2)
  exact t

lemma retrieve {D : Chamber W Place.cost} {z : Scope} {s t : Region W}
    {X : PCat s.stage} {Y : PCat t.stage} {f : QMat (slot X) (slot Y)}
    (h : Moored X Y f) (hm : Mellow (D.rel z i) (f.pull (berth i)))
    {a b : Slope} (e : a < b) :
    ∃ g : Cargo W ⟨X.l i,a⟩ ⟨Y.l i,b⟩, g.fin = f.pull (berth i) ∧
      Keeps (D.atIndex i) z g ∧ g.Warmth := by
  have s := hm.supp
  obtain ⟨_,r,_,m⟩ := hm
  obtain ⟨g,f,w⟩ := Compatible.heated (X := ⟨X.l i,a⟩) (Y := ⟨Y.l i,b⟩)
    (h.compatible i) ⟨_,r,m⟩ e.le
  exact ⟨g,f,by rw [Keeps,f]; exact s,w⟩

namespace Chamber.Fleet
variable {D : Chamber W Place.cost} {k : ℤ} (F : D.Fleet k)
  (i : Place) (j : Tri) (T : F.Link j) (hn : F.Sunk j T)

include hn in
lemma mellow_D (n) : Mellow (D.rel (VL j) i) ((T.liftD n).pull (berth i)) := by
  rw [Tie.liftD,QMat.pull_t]
  exact (sound_mellow i (T.warm_back n) (edged_soft (hn _)) (edged_soft (hn _))).arrange ..

include hn in
lemma mellow_η (n) : Mellow (D.rel (VBL j) i) ((T.liftη n).pull (berth i)) := by
  rw [Tie.liftη,QMat.ofColumn,QMat.pull_arrange]
  exact (sound_mellow i (T.warm_η n) (D.edged_vac _) ((edged_soft (F.nailed (.b j) n)).tensor
    (splitBL j) (edged_soft (hn n)))).arrange ..

include hn in
lemma mellow_e (n) : Mellow (D.rel (VLC j) i) ((T.liftE n).pull (berth i)) := by
  rw [Tie.liftE,QMat.ofRow,QMat.ofColumn,QMat.pull_arrange,QMat.pull_t]
  have m := sound_mellow i (T.warm_e n) ((edged_soft (hn n)).tensor (splitLC j)
    (edged_soft (F.nailed (.c j) n))) (D.edged_vac _)
  apply Mellow.arrange
  exact m.arrange ..

abbrev here_D (n) :=
  retrieve i (T.moored_D n) (F.mellow_D i j T hn n)
    (show midSlope n < midSlope (n+1) from ramp_strictMono _ (by omega))

abbrev here_η (n) :=
  retrieve i (T.moored_η n) (F.mellow_η i j T hn n) (mid_high n)

abbrev here_e (n) :=
  retrieve i (T.moored_E n) (F.mellow_e i j T hn n) (low_mid n)

lemma sound_sq (n) : ((T.liftD (n+1)).pull (berth i)).rev ((T.liftD n).pull (berth i)) = 0 := by
  rw [Tie.liftD,Tie.liftD,QMat.pull_t,QMat.pull_t,QMat.rev,QMat.t_t,QMat.t_t,← QMat.pull_mul,
    ← view_comp,T.square]
  have h := view_sub (T.back (n+1) ≫ T.back n) (T.back (n+1) ≫ T.back n)
  rw [sub_self, sub_self] at h
  rw [h]
  rfl

@[instance_reducible]
def thread : Thread (F.atSpire i (.b j)) (F.atSpire i (.c j)) where
  list n := (T.L n).l i
  bounded := T.bounded i
  lam n := (F.here_D i j T hn n).choose
  local_lam n := (F.here_D i j T hn n).choose_spec.2.1
  warm_lam n := (F.here_D i j T hn n).choose_spec.2.2
  η n := (F.here_η i j T hn n).choose
  local_η n := (F.here_η i j T hn n).choose_spec.2.1
  warm_η n := (F.here_η i j T hn n).choose_spec.2.2
  e n := (F.here_e i j T hn n).choose
  local_e n := (F.here_e i j T hn n).choose_spec.2.1
  warm_e n := (F.here_e i j T hn n).choose_spec.2.2
  sq n := by
    apply Cargo.fin_injective
    erw [Cargo.rev_fin, (F.here_D i j T hn _).choose_spec.1,
      (F.here_D i j T hn _).choose_spec.1]
    exact F.sound_sq i j T n
  chain_η n := by
    have e := congrArg (QMat.pull (berth i)) (T.liftη_chain n)
    rw [QMat.pull_mul,QMat.pull_rev] at e
    apply Cargo.fin_injective
    erw [Cargo.mul_fin,Cargo.rev_fin,(F.here_η i j T hn _).choose_spec.1,
      (F.here_η i j T hn _).choose_spec.1,(F.here_D i j T hn _).choose_spec.1,
      ← F.sound_native_d]
    exact e
  chain_e n := by
    have e := congrArg (QMat.pull (berth i)) (T.liftE_chain n)
    rw [QMat.pull_mul,QMat.pull_rev] at e
    apply Cargo.fin_injective
    erw [Cargo.mul_fin,Cargo.rev_fin,(F.here_e i j T hn _).choose_spec.1,
      (F.here_e i j T hn _).choose_spec.1,(F.here_D i j T hn _).choose_spec.1,
      ← F.sound_native_d]
    exact e

lemma thread_η (n) : ((F.thread i j T hn).η n).fin = (T.liftη n).pull (berth i) :=
  (F.here_η i j T hn n).choose_spec.1

lemma thread_e (n) : ((F.thread i j T hn).e n).fin = (T.liftE n).pull (berth i) :=
  (F.here_e i j T hn n).choose_spec.1

lemma thread_turn (n) : ((F.thread i j T hn).turn n).fin =
    sound i (T.snake (D.adds (splitBL_C j).swap) (D.adds (splitB_LC j)) n) := by
  erw [sound,T.view_snake,QMat.pull_rev,Thread.turn,Cargo.rev_fin,thread_η,thread_e]

namespace Meet
variable {F i} {X : D.PointX} {p : PMor k X X} (S : Seed X p) (M : F.Meet X p i)

abbrev part (q r : Fresh) : Beam (F.atSpire i q) (F.atSpire i r) :=
  (M.roster S).T (.made q) (.made r)

lemma turns (j : Tri) (T : F.Link j) (hn : F.Sunk j T) (h : F.Snakes j T) :
    Works k (triple j) (F.thread i j T hn).turn ∧
    Agree False k (triple j)
      (M.part S (.b j) (.b j) * ((F.thread i j T hn).turn * M.part S (.b j) (.c j)))
      (M.part S (.b j) (.b j)) := by
  obtain ⟨f,hf,e⟩ := h
  have h : F.Hears i f (F.thread i j T hn).turn := fun n =>
    (F.thread_turn i j T hn n).trans (congrArg (sound i) (hf n).symm)
  refine ⟨h.works,?_⟩
  have hb : homeF (.b j) ⊆ triple j := trB j
  have hc : homeF (.c j) ⊆ triple j := trC j
  have hp : Works k (triple j) (M.part S (.b j) (.b j)) :=
    ((M.roster S).works _ _).grow (pair_sub hb hb)
  refine Agree.trans ?_ ((M.roster S).comp _ _ _ _ hb hb hb).weaken
  rw [Agree, ← Beam.mul_sub, ← Beam.mul_assoc, hp.frame, Beam.mul_assoc, Beam.mul_sub,
    ← Beam.mul_assoc _ (F.thread ..).turn, h.works.frame, Beam.mul_assoc _ _ (M.part S (.b j) (.c j))]
  exact ((M.hears S hb hc).comp h).bounds_post (M.hears S hb hb)
    ((PMor.classOf_comp ..).trans e) hp ((M.roster S).strong _ _)

/-- Full package on one placement. -/
@[instance_reducible]
def harbor (T : ∀ j, F.Link j) (hn : ∀ j, F.Sunk j (T j)) (h : ∀ j, F.Snakes j (T j)) :
    Harbor (D.atIndex i) k where
  toRoster := M.roster S
  t j := F.thread i j (T j) (hn j)
  B_thin j n := F.thin j n i
  L_thin j n := (T j).thin n i
  turn_works j := (M.turns S j _ (hn j) (h j)).1
  snakes j := (M.turns S j _ (hn j) (h j)).2

end Meet
end Chamber.Fleet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
