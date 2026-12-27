module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Temporary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cast.Kit

/-! ## Taut -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P6.Motion.Drum
open _root_.CategoryTheory CategoryTheory Limits Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Probe

variable {R : Realization} {D I K : Type} {u : I → ℝ} {v : K → ℝ}

variable (d : Drum R D)
variable {X Y Z : I × D → Raw R.A}

abbrev fix (X : I × D → Raw R.A) : d.Field I :=
  ⟨fun i _ p => X (i,p)⟩

abbrev Line (u : I → ℝ) (X Y : I × D → Raw R.A) :=
  (d.tempo u).Hom (d.fix X) (d.fix Y)

abbrev line (f : ∀ i, X i ⟶ Y i) : d.fix X ⟶ d.fix Y :=
  fun i _ p => f (i,p)

abbrev loft (X : I × D → Raw R.A) := (air R).obj ∘ X

abbrev send (f : ∀ i, X i ⟶ Y i) : Web.VH (loft X) (loft Y) :=
  fun i => (air R).map (f i)

abbrev LineAir (X Y : I × D → Raw R.A) := d.g.EOp (loft X) (loft Y)

/-- The temporary action has an arch representative. -/
def Taut (α : d.Line u X Y) (b : d.LineAir X Y) : Prop :=
  ∃ a, d.mark u a = α ∧ ∀ i j e, Carries (a i j e) (b (i,e.val))

variable {d}
namespace Taut
variable {α α' : d.Line u X Y} {b b' : d.LineAir X Y}

lemma zero : d.Taut (0 : d.Line u X Y) 0 :=
  ⟨0,map_zero _,fun _ _ _ => .zero⟩

lemma add (h : d.Taut α b) (k : d.Taut α' b') :
    d.Taut (α+α') (b+b') := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨a',rfl,k⟩ := k
  exact ⟨_,map_add ..,fun i j e => (h i j e).add (k ..)⟩

lemma neg (h : d.Taut α b) : d.Taut (-α) (-b) := by
  obtain ⟨a,rfl,h⟩ := h
  exact ⟨_,map_neg ..,fun i j e => (h i j e).neg⟩

lemma sub (h : d.Taut α b) (k : d.Taut α' b') : d.Taut (α-α') (b-b') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

lemma pre (h : d.Taut α b) (f : ∀ i, Z i ⟶ X i) :
    d.Taut ((d.tempo u).pre (d.line f) α) (d.g.pre (send f) b) := by
  obtain ⟨a,rfl,h⟩ := h
  rw [pre_mark]
  exact ⟨_,rfl,fun i j e => (h i j e).pre (f _)⟩

lemma post (h : d.Taut α b) (f : ∀ i, Y i ⟶ Z i) :
    d.Taut ((d.tempo u).post α (d.line f)) (d.g.post b (send f)) := by
  obtain ⟨a,rfl,h⟩ := h
  rw [post_mark]
  exact ⟨_,rfl,fun i j e => (h i j e).post (f _)⟩

open Web

lemma pull (h : d.Taut α b) (r : K → I) (hr : Lin v (u ∘ r)) :
    d.Taut (X := X ∘ rerow r) (Y := Y ∘ rerow r)
      (d.zip r hr α) (d.g.pull r b) := by
  obtain ⟨a,rfl,h⟩ := h
  rw [zip_mark]
  exact ⟨_,rfl,fun k => h (r k)⟩

lemma batch (β : I → Type) [∀ i, Fintype (β i)] (hβ : ExpLin u (fun i => Fintype.card (β i)))
    {α : d.Line (u ∘ Sigma.fst (β := β)) (X ∘ rerow Sigma.fst) (Y ∘ rerow Sigma.fst)} {b}
    (h : d.Taut α b) : d.Taut (X := X) (Y := Y)
      (d.roll (X := d.fix X) (Y := d.fix Y) β hβ α) (d.g.batch β b) := by
  obtain ⟨a,rfl,h⟩ := h
  erw [roll_mark]
  refine ⟨_,rfl,fun i j e => ?_⟩
  rw [batch_apply,Web.batch]
  exact Carries.sum _ _ _ (fun z => h ⟨i,z⟩ j e)

open scoped ENNReal

lemma low (h : d.Taut (0 : d.Line u X Y) b) :
    ∃ m, ExpLin u m ∧ ∀ i (j : d.Fine), ∃ T : ∀ q, (loft Y (i,q)).Space,
      (∀ q, (T q).rank ≤ ENNReal.ofReal (m i * δ j)) ∧
      (∀ e : d.Ed j, b (i,e.val) ≫ (T _).π.over _ = 0) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨m,hm,k⟩ := (d.mark_zero ..).mp ha
  refine ⟨_,hm,fun i j => ?_⟩
  obtain ⟨T,t,r⟩ := k i j
  exact ⟨T,fun q => (t q).2,fun e => (r e).density (h i j e)⟩

lemma quiet (h : d.Taut (0 : d.Line u X Y) b)
    {V W : I × D → Ban ℝ R.sat} (p : Web.VH V (loft X)) (q : Web.VH (loft Y) W)
    (r : Rate I) :
    d.g.Quiet u r (d.g.pre p (d.g.post b q)) := by
  intro K l v hl s hs
  obtain ⟨m,hm,k⟩ := h.low
  obtain ⟨A,ha⟩ := ((hm.moderate.comp l).mono hl).bound
  obtain ⟨B,hb⟩ := hs
  refine Pass.ofTarget (Growth.const d.start + (A + B)) (fun i n le => ?_)
  simp at le
  let j : d.Fine := ⟨n, by
    exact_mod_cast (le_add_of_nonneg_right
      (add_nonneg (A.nonneg |v i|) (B.nonneg _))).trans le⟩
  obtain ⟨T,t,z⟩ := k (l i) j
  have small : ENNReal.ofReal ((m ∘ l) i * δ j) ≤ rankFee (s i) := by
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (ha i)) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change _ + -(n : ℝ) ≤ _
    linarith [(le_abs_self _).trans (hb i)]
  refine ⟨fun x => (T x).push (q _), fun x => ((T x).rank_push_le _).trans ((t x).trans small),
    fun e he => ?_⟩
  change ((p _).over _ ≫ b (l i,e) ≫ (q _).over _) ≫
    ((T _).push (q _)).π.over _ = 0
  rw [Category.assoc,Category.assoc]
  erw [← Ban.comp_over, ← Ban.Space.π_quotMap _ (show (T _).push _ ≤ _ from le_rfl),
    Ban.comp_over, ← Category.assoc (b _), z ⟨e,he⟩, zero_comp, comp_zero]

end Taut

end BSD.P6.Motion.Drum
end

/-! ## Broadcast -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P6.Motion
open Web
open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol Ban

variable {P : Probe.{0}} [P.Saturated] {W : Ban ℝ P} {D I : Type}
variable {G : Web P D} (d : G.Cast W) {A : Base W I} {X Y : A.FCat D}

lemma Web.Cast.wave_expand (a : Rod X Y) (i : I) (e : G.E) :
    d.wave a (i,e) = ∑ j : a.s i,
      (run a.f (i,G.p e) ≫ π _ j).over _ ≫ d.m e ≫
      (ι _ j ≫ run a.g (i,G.q e)).over _ := by
  rw [Cast.wave,Web.post,Web.pre,Cast.bar,diag,Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun _ _ => by simp only [comp_over,Category.assoc])

variable (m : I → Log.Shape)
abbrev shaft (m : I → Log.Shape) (i) := (m i).carrier
abbrev slotF (A : Base W I) (D : Type) :=
  (A.sig (shaft m)).staticObj D (.const 1)
abbrev partF (X : A.FCat D) := (A.sigRaw (shaft m)).obj X

variable (hs : A.Static m) (f : partF m X ⟶ slotF m A D) (g : slotF m A D ⟶ partF m Y)

include hs in
abbrev wand : Rod X Y where
  s := m
  hs := hs
  f := {
    mat ip := Matrix.of fun z j => f.mat (⟨ip.1,z⟩,ip.2) () j
    good := ⟨hs.pull _, X.size,fun _ _ _ => f.good.mem ..,by
      obtain ⟨B,h⟩ := f.good.wt
      exact ⟨B,fun x => h ⟨(⟨x.1.1,x.2.1⟩,x.1.2),(),x.2.2⟩⟩⟩
  }
  g := {
    mat ip := Matrix.of fun j z => g.mat (⟨ip.1,z⟩,ip.2) j ()
    good := ⟨Y.size,hs.pull _,fun _ _ _ => g.good.mem ..,by
      obtain ⟨B,h⟩ := g.good.wt
      exact ⟨B,fun x => h ⟨(⟨x.1.1,x.2.2⟩,x.1.2),x.2.1,()⟩⟩⟩
  }

lemma wand_wave :
    d.wave (wand m hs f g) =
    G.batch (shaft m) (X := field X) (Y := field Y)
      (G.post (G.pre (run f) (d.bar (.const 1))) (run g)) := by
  let r : Rod (partF m X) (partF m Y) := ⟨_,.const 1,f,g⟩
  change _ = G.batch (shaft m) (X := field X) (Y := field Y) (d.wave r)
  funext ⟨i,e⟩
  erw [d.wave_expand, Web.batch]
  refine Finset.sum_congr rfl fun z _ => ?_
  have a (p) : run (wand m hs f g).f (i,p) ≫ π _ z = run r.f (⟨i,z⟩,p) ≫ π _ () := by
    refine Ban.pi_ext' fun _ => ?_
    rw [run,run,ι_matrixPi_π,ι_matrixPi_π]
    rfl
  have b (p) : ι _ z ≫ run (wand m hs f g).g (i,p) = ι _ () ≫ run r.g (⟨i,z⟩,p) := by
    refine Ban.pi_ext fun _ => ?_
    erw [run,run,Category.assoc,Category.assoc,ι_matrixPi_π,ι_matrixPi_π]
    rfl
  erw [a,b,d.wave_expand,Fintype.sum_unique (ι := Unit)]

end BSD.P6.Motion
end

/-! ## Listener -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P6.Motion.Drum
open _root_.CategoryTheory CategoryTheory Limits Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Probe

variable {R : Realization} {D I K : Type} {u : I → ℝ} {v : K → ℝ}

open Web

variable (d : Drum R D)

/-- Cast realization, abstracted to lighten type checking. -/
structure Listener (G : EdgeKit R.W.arch D) where
  cast : d.g.Cast R.W.arch
  hears {I : Type} {A : Base R.W.arch I} {x y} :
    (G.raw A).Hom x y → d.g.Arrow x y → Prop
  mask {I : Type} {A : Base R.W.arch I} {s} (hs : A.Static s) :
    hears (G.mask A hs) (cast.bar hs)
  eq {I : Type} {A : Base R.W.arch I} {x y} {a a' : (G.raw A).Hom x y} {f f'} :
    hears a f → hears a' f' → d.g.Quiet A.u (rate A) (f-f') → a = a'
  pre {I : Type} {A : Base R.W.arch I} {x y z} {a : (G.raw A).Hom x y} {f} :
    hears a f → ∀ g : z ⟶ x, hears ((G.raw A).pre g a) (d.g.pre (run g) f)
  post {I : Type} {A : Base R.W.arch I} {x y z} {a : (G.raw A).Hom x y} {f} :
    hears a f → ∀ g : y ⟶ z, hears ((G.raw A).post a g) (d.g.post f (run g))
  pull {I K : Type} {A : Base R.W.arch I} {B : Base R.W.arch K} {x y}
      {a : (G.raw A).Hom x y} {f} {r : K → I} :
    hears a f → ∀ hr : A.Change r B,
      hears ((G.pullRaw hr).edge a) (d.g.bring hr f)

def ear (c : d.g.Cast R.W.arch) : d.Listener c.kit where
  cast := c
  hears := c.Speaks
  mask := c.speaks_mask
  eq h k := (h.eq_iff k).mpr
  pre := Cast.Speaks.pre
  post := Cast.Speaks.post
  pull := Cast.Speaks.pull

end BSD.P6.Motion.Drum
end

/-! ## Chord -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P6.Motion.Drum
open _root_.CategoryTheory CategoryTheory Limits Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Probe

variable {R : Realization} {D I K : Type} {u : I → ℝ} {v : K → ℝ}

open Web
variable {A : Base R.W.arch I}

/-- Framed display of an integral family after arch evaluation. -/
structure Booth (X : I × D → Raw R.A) (x : A.Cat D) where
  lift : Web.VH (loft X) (field x.format)
  drop : Web.VH (field x.format) (loft X)
  split (i) : lift i ≫ drop i = 𝟙 _
  proj (i) : drop i ≫ lift i = run x.frameE i

variable {X Y Z : I × D → Raw R.A} {x y z : A.Cat D}

abbrev Booth.pull (p : Booth X x) {B : Base R.W.arch K} {r : K → I} (hr : A.Change r B) :
    Booth (X ∘ row r) ((hr.reindex D).functor.obj x) where
  lift i := p.lift (row r i)
  drop i := p.drop (row r i)
  split _ := p.split _
  proj _ := p.proj _

/-- Arrow is framed by padded map. -/
def Fits (p : Booth X x) (q : Booth Y y)
    (f : ∀ i, X i ⟶ Y i) (g : x ⟶ y) : Prop :=
  ∀ i, run (Log.Proj.frame g) i = p.drop i ≫ send f i ≫ q.lift i

variable {p : Booth X x} {q : Booth Y y} {s : Booth Z z}

lemma Fits.drop {f g} (h : Fits p q f g) (i) :
    run (Log.Proj.frame g) i ≫ q.drop i = p.drop i ≫ send f i := by
  rw [h,Category.assoc,Category.assoc,q.split,Category.comp_id]

lemma Fits.lift {f g} (h : Fits p q f g) (i) :
    p.lift i ≫ run (Log.Proj.frame g) i = send f i ≫ q.lift i := by
  rw [h,← Category.assoc,p.split,Category.id_comp]

variable (d : Drum R D) {G : EdgeKit R.W.arch D} (c : d.Listener G)

abbrev packet (p : Booth X x) (q : Booth Y y)
    (b : d.LineAir X Y) : d.g.Arrow x.format y.format :=
  d.g.pre p.drop (d.g.post b q.lift)

/-- Relation from temporary edges to final ones: represented by the
same arch slice family. -/
def Chord (p : Booth X x) (q : Booth Y y) (α : d.Line A.u X Y)
    (a : (G.edge A).Hom x y) : Prop :=
  ∃ b, d.Taut α b ∧ c.hears a.val (d.packet p q b)

variable {d c}
namespace Chord
variable {α α' : d.Line A.u X Y} {a a' : (G.edge A).Hom x y}

lemma uniq (h : d.Chord c p q α a) (k : d.Chord c p q α a') : a = a' := by
  obtain ⟨b,t,h⟩ := h
  obtain ⟨b',t',k⟩ := k
  apply Subtype.ext
  apply c.eq h k
  rw [packet,packet,← pre_sub_e,← post_sub_e]
  exact (sub_self α ▸ t.sub t').quiet ..

lemma pre (h : d.Chord c p q α a) {f g} (j : Fits s p f g) :
    d.Chord c s q ((d.tempo _).pre (d.line f) α) ((G.edge _).pre g a) := by
  obtain ⟨b,t,h⟩ := h
  refine ⟨_,t.pre f,?_⟩
  rw [packet, pre_post, ← pre_comp, ← funext j.drop, pre_comp]
  exact c.pre h _

lemma post (h : d.Chord c p q α a) {f g} (j : Fits q s f g) :
    d.Chord c p s ((d.tempo _).post α (d.line f)) ((G.edge _).post a g) := by
  obtain ⟨b,t,h⟩ := h
  refine ⟨_,t.post f,?_⟩
  rw [packet, ← post_comp, ← funext j.lift, post_comp, ← pre_post]
  exact c.post h _

lemma pull (h : d.Chord c p q α a) {B : Base R.W.arch K} {r : K → I} (hr : A.Change r B) (l : Lin B.u (A.u ∘ r)) :
    d.Chord c (p.pull hr) (q.pull hr) (d.zip r l α) ((G.pull hr).edge a) := by
  obtain ⟨_,t,h⟩ := h
  exact ⟨_,t.pull r l,c.pull h hr⟩

lemma equivar {α : d.Line A.u X X} {β : d.Line A.u Y Y} {a b}
    (h : d.Chord c p p α a) (k : d.Chord c q q β b)
    {f g} (j : Fits p q f g)
    (e : (d.tempo _).Equivar (d.line f) α β) :
    (G.edge _).Equivar g a b := by
  have t := h.post j
  rw [e] at t
  exact t.uniq (k.pre j)

lemma fromRaw {b} (t : d.Taut α b)
    {a} (h : c.hears a (d.packet p q b)) :
    ∃ g, d.Chord c p q α g ∧ g.val = a := by
  refine ⟨⟨a,?_,?_⟩,⟨b,t,h⟩,rfl⟩
  · apply c.eq (c.pre h _) h
    have e : (fun i => run x.frameE i ≫ p.drop i) = p.drop := funext fun i => by
      rw [← p.proj, Category.assoc,p.split,Category.comp_id]
    rw [packet, ← pre_comp,e,sub_self]
    exact .zero
  · apply c.eq (c.post h _) h
    have e : (fun i => q.lift i ≫ run y.frameE i) = q.lift := funext fun i => by
      rw [← q.proj, ← Category.assoc,q.split,Category.id_comp]
    rw [packet, pre_post, ← post_comp,e,sub_self]
    exact .zero

end Chord

end BSD.P6.Motion.Drum
end

/-! ## Circuit -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P6.Motion.Drum
open _root_.CategoryTheory CategoryTheory Limits Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Probe

variable {R : Realization} {D I K : Type} {u : I → ℝ} {v : K → ℝ}

open Web Ban

abbrev color (R : Realization) := Lat.archAct R.W.actA
abbrev bright (R : Realization) := Raw.baseChange (color R)
abbrev shine (R : Realization) := Ban.evalRaw (RingHom.id (End R.W.arch))

section
variable {x y : Raw (End R.W.arch)}

def plug (x : Raw (End R.W.arch)) : (shine R).obj x ⟶ R.W.arch.pow x.shape :=
  liftPi (evalProj _ _)
def jack (x : Raw (End R.W.arch)) : R.W.arch.pow x.shape ⟶ (shine R).obj x :=
  descPi (evalIncl _ _)

lemma split : plug x ≫ jack x = 𝟙 _ := by
  rw [plug, jack,← Category.id_comp (descPi _),←pi_total]
  simp only [Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc,ι_descPi,liftPi_π_assoc]
  exact (rawFrame _ _).total

lemma jack_plug (f : x ⟶ y) :
    jack x ≫ (shine R).map f ≫ plug y = matrixPi f.matrix := by
  rw [plug,jack,eq_matrixPi_iff]
  intro i j
  simp [shine]
  rfl

lemma jack_proj : jack x ≫ plug x = matrixPi x.proj := by
  simpa using jack_plug (𝟙 x)

end
variable {A : Base R.W.arch I} {x y : A.exact.Cat D}
variable {X Y : I × D → Raw R.A}

abbrev read (x : A.exact.Cat D) (i : I × D) : Raw (End R.W.arch) :=
  (Proj.eval _ i).obj x

abbrev Circuit (X : I × D → Raw R.A) (x : A.exact.Cat D) :=
  ∀ i, (bright R).obj (X i) ≅ read x i

variable (p : Circuit X x) (q : Circuit Y y)

abbrev board (p : Circuit X x) : Booth X x where
  lift i := (shine R).map (p i).hom ≫ plug _
  drop i := jack (read x i) ≫ (shine R).map (p i).inv
  split i := by erw [Category.assoc,← Category.assoc (plug _),split,Category.id_comp, Iso.map_hom_inv_id]; rfl
  proj i := by erw [Category.assoc,Iso.map_inv_hom_id_assoc,jack_proj]; rfl

lemma fits_board (f : ∀ i, X i ⟶ Y i) (g : x ⟶ y)
    (hf : ∀ i, g.mat i =
      ((p i).inv ≫ (bright R).map (f i) ≫ (q i).hom).matrix) :
    Fits (board p) (board q) f g := by
  intro i
  change matrixPi (g.mat i) = _
  erw [hf,← jack_plug,Functor.map_comp,Functor.map_comp,
    Category.assoc,Category.assoc,← Category.assoc]

end BSD.P6.Motion.Drum
end

end OAI.NumberTheory.BirchSwinnertonDyer
