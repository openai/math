module

public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Activation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Album
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena.Reels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Source
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.Fr.TwinBasic
import OAI.NumberTheory.Langlands.Merge
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Cofinal
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Gauge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PulseEcho
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Feed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Good
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice

/-!
# Binding in the arena via observed directions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}

variable {j : Post E} {I : Type} {J : I → Post E}

namespace Arena

variable (D : Arena E) {P Q R : Track Λ j} {x y : State D.gen A} {z : Watch Λ A}

abbrev pick (z : Watch Λ A) (j : Post E) : Fr.Pickup j.1 (D.loc j) A ι :=
  ⟨D.meter j, Λ.fin j.1, fun a => ⟨_, (z.read a).property _⟩⟩

abbrev Got (P : Track Λ j) (z : Watch Λ A) := (D.pick z j).Receives P.path

structure Printed (P : Track Λ j) (z : Watch Λ A) (x : State D.gen A) : Prop where
  got : D.Got P z
  hit : ((D.W.sun j).atLab A).dir x = (D.pick z j).dir P.path

variable [D.Good] [Fr.Observation]

lemma laws (z : Watch Λ A) (j : Post E) : (D.pick z j).Laws D.w :=
  Fr.Observation.laws _ (Good.player j)

variable {D}

lemma got (h : P.Inside) {t b} (ht : 0 < t) (hb : P.through b t) (hz : z.Even b) :
    D.Got P z :=
  ⟨h,t,ht,b,hb,(D.laws z j).uniform ht.le hb hz⟩

lemma Printed.heard (p : D.Printed P z x) {t b} (ht : 0 < t) (hb : P.through b t) :
    Heard (P.env b).lab (z.view b) t ((P.env b).point (D.meter _) P.path t) (D.send j t x) := by
  have k := D.laws z j
  have e : D.send j t x = _ := (k.dir_iff p.got).mp p.hit t ht
  rw [e]
  exact k.heard p.got ht.le hb le_rfl

lemma Printed.zero (g : D.Got P z) (e : P.Empty) :
    D.Printed P z 0 := by
  refine ⟨g,?_⟩
  have h := (D.laws z j).speed g
  change _ = _ * P.pace at h
  rw [show P.pace = 0 from e] at h
  symm; simpa using h

lemma Printed.lift (p : D.Printed P z x) (g : D.Got Q z)
    (u : P.Under Q) (e : P.pace = Q.pace) :
    D.Printed Q z x := by
  refine ⟨g,p.hit.trans ?_⟩
  have k := D.laws z j
  have h := k.pairing_sub p.got g u
  rw [pairing,k.speed p.got,k.speed g] at h
  change (_ * P.pace + _ * Q.pace - _) / _ = _ * Q.pace at h
  rw [e] at h
  apply dist_eq_zero.mp
  exact sq_eq_zero_iff.mp (by linarith)

lemma Printed.splice (p : D.Printed P z x) (q : D.Printed Q z y) (g : D.Got R z)
    (s : P.Splice Q R) : D.Printed R z (coneAdd x y) :=
  ⟨g,((D.laws z j).merge p.got q.got g s p.hit q.hit (SunMap.recover _ _ _
    (Good.recognize j x y))).2⟩

variable [Panel] {s : Scene ι E κ} {z : Watch s.Λ A}

omit [Fr.Observation] [D.Good] in
lemma inside (h : s.Good j.2) : (D.track s j).Inside :=
  ⟨s.step ..,h.upper D.P⟩

lemma got_scene (h : s.Good j.2) (hz : s.Even z j.2) :
    D.Got (D.track s j) z := by
  obtain ⟨_,sc,e⟩ := hz
  obtain ⟨_,ht,b⟩ := sc.exists_bounds D.P h
  exact got (inside h) ht b e

lemma printed_scene (h : s.Good j.2) (hz : s.Even z j.2) :
    D.Printed (D.track s j) z x ↔ D.Projects s j z x := by
  constructor
  · intro p t ht
    obtain ⟨_,b⟩ := (h.fine D.P t).exists
    exact ⟨_,b,p.heard ht b⟩
  · have g := got_scene (D := D) h hz
    have k := D.laws z j
    refine fun p => ⟨g,(k.dir_iff g).mpr fun t ht => ?_⟩
    obtain ⟨_,b,v⟩ := p t ht
    exact Heard.unique v (k.heard g ht.le b le_rfl)

theorem binds : D.Binds := by
  intro ι κ _ _ _ A s z j g hz _ _ _ _ _ _ X Y Z _ _ eq le plain px py
  have lx : X.count ≤ Z.count := by rw [eq]; exact fun _ _ => Nat.le_add_right ..
  have ly : Y.count ≤ Z.count := by rw [eq]; exact fun _ _ => Nat.le_add_left ..
  obtain ⟨_,sc,e⟩ := hz
  have hx := (printed_scene (g.change X) ⟨_,sc.mono g (lx.trans le),e⟩).mpr px
  have hy := (printed_scene (g.change Y) ⟨_,sc.mono g (ly.trans le),e⟩).mpr py
  have ez : (s.change Z).Even z j.2 := ⟨_,sc.mono g le,e⟩
  apply (printed_scene (g.change Z) ez).mp
  have gz := got_scene (D := D) (g.change Z) ez
  refine hx.splice hy gz ?_
  have f := FoldAPI.laws (s.θ j.2) (g.frSplit D.P)
  refine ⟨(f.rate Z).trans ((Sheet.total_add eq).trans (congrArg₂ _
    (f.rate X).symm (f.rate Y).symm)),f.ordered lx,f.ordered ly,?_⟩
  obtain ⟨C,h⟩ := f.separated X Y (by
    intro t i
    have b : X.count t i + Y.count t i ≤ 1 := by simpa [eq] using plain t i
    omega)
  refine ⟨C,fun t ht => ?_⟩
  obtain ⟨_,a,b⟩ := ((hx.got.toInside.eventually t).and (hy.got.toInside.eventually t)).exists
  exact (Fr.twin_cost a b ht).trans_le (h _ t ht a b)

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Abundance of watches
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A : Lab finiteKit} {Λ : Period ι}

structure Stock (Λ : Period ι) where
  A : Lab finiteKit
  z : Watch Λ A

namespace Stock

instance : Preorder (Stock Λ) where
  le x y := x.z.Grows y.z
  le_refl _ := .refl _
  le_trans _ _ _ := Watch.Grows.trans

instance : Nonempty (Stock Λ) :=
  ⟨⟨finiteKit.unit,⟨0⟩⟩⟩

instance : IsDirectedOrder (Stock Λ) where
  directed x y := ⟨⟨_,x.z.join y.z⟩,x.z.grows_join _,x.z.grows_join' _⟩

lemma generators (Λ : Period ι) :
    ∃ g : ι → Λ.rat, AddSubgroup.closure (Set.range g) = ⊤ := by
  obtain ⟨d,h⟩ := Λ.exists_match
  let g (i : ι) : Λ.rat := ⟨lin d (Pi.single i 1),h.rat.mpr (mem_rat_std.mpr fun j => by
    by_cases e : j = i
    · exact ⟨1,by simp [e]⟩
    · exact ⟨0,by simp [e]⟩)⟩
  refine ⟨g,top_unique fun x _ => ?_⟩
  obtain ⟨y,hy⟩ := (lin d).surjective x
  choose n hn using mem_rat_std.mp (h.rat.mp (by rw [hy]; exact x.property))
  have e : y = ∑ i, n i • (Pi.single i 1 : ι → ℚ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply,hn]
  have : x = ∑ i, n i • g i := by
    apply Subtype.ext
    rw [← hy]
    change _ = Λ.rat.subtype _
    rw [e]
    simp only [map_sum,map_zsmul]
    rfl
  rw [this]
  exact sum_mem fun _ _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _

lemma bits (Λ : Period ι) : ∀ᶠ x : Stock Λ in atTop, x.z.Bits :=
  let ⟨_,gen⟩ := generators Λ
  let ⟨_,z,hz,_⟩ := Watch.bits _ gen
  eventually_atTop.mpr ⟨⟨_,z⟩,fun _ => hz.mono⟩

variable {p : ℕ} [Fact p.Prime]

lemma even (Λ : Period ι) {b : GL ι ℚ_[p]} (le : lat b ≤ lat (Λ.fin p)) :
    ∀ᶠ x : Stock Λ in atTop, x.z.Even b := by
  obtain ⟨_,_,n⟩ := exists_net (Λ.atP b)
  obtain ⟨z,h,_⟩ := Watch.reps (Arena.onto Λ b) le n
  exact eventually_atTop.mpr ⟨⟨_,z⟩,fun _ k => Watch.Grows.even k (Watch.even_reps h)⟩

structure Rich (F : Filter (Stock Λ)) : Prop where
  bits : ∀ᶠ x in F, x.z.Bits
  even {p : ℕ} [Fact p.Prime] {b : GL ι ℚ_[p]} (le : lat b ≤ lat (Λ.fin p)) :
    ∀ᶠ x in F, x.z.Even b

lemma rich (Λ : Period ι) : Rich (atTop : Filter (Stock Λ)) :=
  ⟨bits _, even _⟩

namespace Rich
variable {s : Scene ι E κ} {q : Nat.Primes} {v : AbovePrime E q}

lemma monitor {F : Filter (Stock s.Λ)} (r : Rich F) (g : s.Good v) :
    ∀ᶠ x in F, s.Monitor x.z v := by
  obtain ⟨_,h⟩ := s.exists_large_uniform 0
  have k := h v g
  exact (r.even ((k.screen le_rfl).le g)).mono fun _ e => ⟨g,_,k,e⟩

lemma scene {F : Filter (Stock s.Λ)} (r : Rich F) (g : s.Good v) :
    ∀ᶠ x in F, s.Even x.z v :=
  (monitor r g).mono fun _ ⟨_,_,k,e⟩ => ⟨_,k.screen le_rfl,e⟩

variable [Source E]

lemma fed (s : Scene ι E κ) {F : Filter (Stock s.Λ)} (r : Rich F) :
    ∀ᶠ x in F, s.Fed x.z := by
  unfold Scene.Fed Scene.FedAt
  rw [eventually_and,eventually_all]
  refine ⟨r.bits, fun g => ?_⟩
  obtain ⟨_,v,h,e⟩ := Source.any E s.good g
  exact (monitor r (h v)).mono fun _ m => ⟨_,v,e,m⟩

lemma wide (s : Scene ι E κ) {F : Filter (Stock s.Λ)} (r : Rich F) :
    ∀ᶠ x in F, s.Wide x.z :=
  eventually_all.mpr fun i => fed (s.recolor i) r

end Rich
end Stock
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## From albums to activation
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}

variable {j : Post E} {I : Type} {J : I → Post E}

namespace Arena

open Period
variable {D : Arena E} {P : Track Λ j} {Z : Album Λ J} {hor : D.Zone}

lemma dial_J (P : Track Λ j) (b : P.Prec) (t : ℝ) :
    (P.dial D b t).J.J = Λ.ml := by
  change (Λ.mark _ _).J = _
  rw [← directMark_eq]
  rfl

lemma talk_eq (P : Track Λ j) (z : Watch Λ A) (b : P.Prec) (t : ℝ) :
    (P.dial D b t).talk z = z.view b := by
  change (Λ.mark _ _).catalyst.q ∘ stamp Λ ∘ z.read = _
  rw [← directMark_eq]
  funext a
  let x := Λ.coords.symm (z.read a)
  change (Λ.directMark b).catalyst.q x.val = _
  erw [Mark.catalyst_q _ _ (show _ from x.property),directMark_digit]
  have e : Λ.coords x = z.read a := Λ.coords.apply_symm_apply _
  exact congrArg _ (Subtype.ext (congrArg (place ℚ_[j.1.val]) (congrArg Subtype.val e)))

lemma available (h : P.Inside) (t : ℝ) : ∃ b, P.through b t :=
  let ⟨_,b⟩ := (h.eventually t).exists
  ⟨_,b⟩

variable [D.Good]

lemma Stable.zero (h : D.Stable hor) (A : Lab finiteKit) : hor A 0 :=
  h.clear (WorldLaw.height_zero ..)

omit [D.Good] in
lemma Stable.add (h : D.Stable hor) {x y : State D.gen A} (hx : hor _ x) (hy : hor _ y) :
    hor _ (coneAdd x y) :=
  h.dilate (h.interp hx hy (1/2) (by constructor <;> norm_num)) _ (by norm_num)

lemma rails [Panel] (h : P.Inside) : ∃ R, D.Rails P R := by
  obtain ⟨b,hb⟩ := available h 1
  obtain ⟨_,_,n⟩ := exists_net (Λ.atP b)
  refine ⟨_,onRails zero_lt_one hb n (fun t => ?_)⟩
  obtain ⟨_,v⟩ := ((h.eventually t).and (eventually_lat_uniform_pow _ b)).exists
  exact ⟨_,v⟩

variable [Fr.Observation] [Panel]
variable {F : Filter (Stock Λ)}

omit [Panel] in
lemma received (r : Stock.Rich F) (h : P.Inside) : ∀ᶠ s in F, D.Got P s.z := by
  obtain ⟨_,hb⟩ := available h 1
  exact (r.even hb.le).mono fun _ => got h zero_lt_one hb

structure Run (D : Arena E) (hor : D.Zone) (Z : Album Λ J) (F : Filter (Stock Λ)) : Prop where
  inside (i) : (Z i).Inside
  simultaneous (i o) : ∀ᶠ s in F, ∃ x, hor _ x ∧ D.Printed (Z i) s.z x ∧ D.Printed (Z o) s.z x

lemma prints [Source E] (lev : D.Level hor) (ins : D.Installed)
    (p : Album.Pieced D.P Z) (r : Stock.Rich F) :
    D.Run hor Z F := by
  induction p with
  | scene L S h =>
    refine ⟨fun i => inside (D := D) (h i),fun i o => ?_⟩
    let s := Scene.mk L Λ S
    filter_upwards [r.scene (h i),r.scene (h o),r.wide s] with a ei eo w
    have k := D.seated (ins.seats s) w.fed
    exact ⟨_,lev.wide w,(printed_scene (h i) ei).mpr (k _ (h i) ei),
      (printed_scene (h o) eo).mpr (k _ (h o) eo)⟩
  | nil h empty =>
    refine ⟨h,fun i o => ?_⟩
    filter_upwards [received (D := D) r (h i),received (D := D) r (h o)] with _ gi go
    exact ⟨_,lev.toStable.zero _,.zero gi (empty i),.zero go (empty o)⟩
  | lift _ h u rt x =>
    refine ⟨h,fun i o => ?_⟩
    filter_upwards [x.2 i o,
      received (D := D) r (h i),received (D := D) r (h o)] with _ a gi go
    obtain ⟨_,a,xi,xo⟩ := a
    exact ⟨_,a,xi.lift gi (u i) (rt i),xo.lift go (u o) (rt o)⟩
  | splice _ _ h s x y =>
    refine ⟨h,fun i o => ?_⟩
    filter_upwards [x.2 i o,y.2 i o,
      received (D := D) r (h i),received (D := D) r (h o)] with _ a b gi go
    obtain ⟨_,a,xi,xo⟩ := a
    obtain ⟨_,b,yi,yo⟩ := b
    exact ⟨_,lev.toStable.add a b,xi.splice yi gi (s i),xo.splice yo go (s o)⟩

variable {η : ℝ}

lemma Printed.tuned {z : Watch Λ A} {x : State D.gen A} (p : D.Printed P z x)
    (f : D.Fuse) {a : Bow ι} {r : Recipe ι M A} {ε}
    (enc : Encoded m a z r ε) (he : 0 < ε) (le : ε + ε * √D.w ≤ η) :
    D.Tuned P m (r.output 1 x) a η := by
  filter_upwards [f.atSite he r x j,eventually_gt_atTop 0] with t k ht b hb
  have h := enc _ _ (dial_good ht.le hb) (dial_J ..) (D.send j t x) 0 (by
    intro _ _ _ _ _ _ law
    apply le_of_eq
    apply dist_eq_zero.mpr
    apply law
    rw [talk_eq]
    exact p.heard ht hb)
  exact (dist_triangle_right ..).trans ((add_le_add k h).trans (by
    rw [show (P.dial D b t).scale D.w = t * √D.w from rfl]
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right le ht.le)))

variable [EncoderAPI] (lev : D.Level hor) (f : D.Fuse) (W : Width ι)
  (hm : m.Valid) (p : D.Run hor Z atTop)
include lev f W hm p

lemma shows_both (i o : I) (v : Twine ι) (he : 0 < η) :
    ∃ x, hor _ x ∧ ∃ u, D.Tuned (Z i) m x ⟨u,v⟩ η ∧ D.Tuned (Z o) m x ⟨u,v⟩ η := by
  obtain ⟨_,n,g⟩ := exists_net Λ
  obtain ⟨s,k⟩ := eventually_atTop.mp (p.simultaneous i o)
  obtain ⟨r,b⟩ := s.z.bound
  obtain ⟨ε,pos,le⟩ : ∃ ε > 0, ε + ε*√D.w ≤ η :=
    ⟨η/(1+√D.w),by positivity,le_of_eq (by field_simp)⟩
  obtain ⟨u,_,build⟩ := EncoderAPI.build W hm v (n.trans (le_max_left _ r)) pos
  have ml : IsML Λ.ml := by
    obtain ⟨_,hb⟩ := available (p.inside i) 0
    have m := (dial_good (D := D) le_rfl hb).valid.lattice
    rwa [dial_J] at m
  obtain ⟨_,z,r,_,growth,_,enc⟩ := build ml (fun y =>
    let ⟨_,a,b⟩ := g y; ⟨_,a,le_max_of_le_left b⟩) s.z (b.mono (le_max_right ..))
  obtain ⟨_,h,w,w'⟩ := k ⟨_,z⟩ growth
  exact ⟨_,f.preserves lev.toStable r h,_,w.tuned f enc pos le,w'.tuned f enc pos le⟩

lemma premiere [BraidAPI] [RealAPI] :
    ∃ x, hor _ x ∧ ∀ i, D.Tracks (Z i) m x := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨_,lev.toStable.zero M,isEmptyElim⟩
  | inr h =>
    obtain ⟨i⟩ := h
    have inside := p.inside
    obtain ⟨R,rails⟩ := rails (D := D) (inside i)
    obtain ⟨v,cz⟩ := Bow.exists_cozy W hm R
    obtain ⟨x,a,k⟩ := center rails cz lev.toStable fun η he =>
      let ⟨_,a,_,b,_⟩ := shows_both lev f W hm p i i (v η) he
      ⟨_,a,_,b⟩
    refine ⟨_,a,fun o η he T => ?_⟩
    obtain ⟨ε,pos,le⟩ : ∃ ε > 0, ε*(1+√D.w) + ε ≤ η :=
      ⟨η/(1+√D.w+1),by positivity,le_of_eq (by field_simp)⟩
    obtain ⟨_,_,_,b,w⟩ := shows_both lev f W hm p i o (v ε) pos
    obtain ⟨t,h,g⟩ := ((eventually_ge_atTop T).and
      (w.pays ((add_le_add (k ε pos b) le_rfl).trans le))).exists
    obtain ⟨_,l⟩ := available (inside o) t
    exact ⟨_,_,_,h,l,g _ l⟩

end Arena

theorem film {B : Base} {N : Sky finiteKit B.R} {H : House B N E} {hor : Region N}
    [H.D.Good] [Panel] [Source E] [Fr.Observation] [EncoderAPI] [BraidAPI] [RealAPI] [FilmAlbum]
    (act : Activation H) (lev : H.D.Level hor) (ins : H.D.Installed)
    (wide : ∀ (ι : Type) [Fintype ι], Nonempty (Width ι)) (f : H.D.Fuse) :
    FilmAPI B N E H.P H.meter hor H.w := by
  constructor
  intro ι _ _ _ F hf _ hm
  obtain ⟨W⟩ := wide ι
  have run := Arena.prints lev ins (FilmAlbum.pieced H.P F hf) (Stock.rich _)
  obtain ⟨_,a,h⟩ := Arena.premiere lev f W hm run
  exact ⟨_,a,fun {p v} l g => act.bound hm (h ⟨⟨p,v⟩,l,g⟩)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
