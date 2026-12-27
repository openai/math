module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Periodic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank

/-!
# Relative torsion

Reference e split with homotopy h. On thin subobjects carrying d−e
and stable under e,h, take the difference of traces. Independence
by common enlargement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

section

variable {X M N K : Idx → Obj G P}

structure Split (e h : Odd X) : Prop where
  square : Square e
  eqn (k ξ) : h k.bar (e k ξ) + e k.bar (h k ξ) = ξ

theorem Split.clean {e h : Odd X} (he : Split e h) : Clean e :=
  fun k => ⟨he.square k,fun _ y l z => ⟨_,l.map (h k.bar),by simpa [z] using he.eqn k.bar y⟩⟩

def Stable (i : Even M X) (d : Odd X) : Prop :=
  ∀ k ξ, d k (i k ξ) ∈ Set.range (i k.bar)

def restriction (d : Odd X) (i : Even M X) : Odd M :=
  Classical.epsilon (fun d' => Chain d' d i)

variable {i : Even M X} {d e h : Odd X}

theorem Chain.stable {d' : Odd M} (hi : Chain d' d i) : Stable i d :=
  fun _ _ => ⟨_,(hi.app ..).symm⟩

theorem Stable.chain (s : Stable i d) (m : ∀ k, Reflects (i k)) :
    Chain (restriction d i) d i := by
  choose d' hd using fun k => (m k.bar).lift (i k ≫ d k) (s k)
  exact Classical.epsilon_spec (p := fun d' => Chain d' d i) ⟨d',fun k => (hd k).symm⟩

theorem Chain.restriction {d' : Odd M} (hi : Chain d' d i) (m : ∀ k, Reflects (i k)) :
    restriction d i = d' := by
  funext k
  have := (m k.bar).mono
  rw [← cancel_mono (i k.bar), ← hi.stable.chain m, hi]

structure Thin {A B : Obj G P} (i : Elt A ⟶ Elt B) : Prop where
  subexp : SubexpRank A
  embeds : Embeds i

theorem Thin.reflects {A B : Obj G P} {i : Elt A ⟶ Elt B} (t : Thin i) :
    Reflects i := t.embeds.reflects

def Factors (i : Even M X) (j : Even N X) : Prop :=
  ∀ k, ∃ v, Embeds v ∧ v ≫ j k = i k

def Ample (e h : Odd X) : Prop :=
  ∀ ⦃M N⦄ ⦃i : Even M X⦄ ⦃j : Even N X⦄,
    (∀ k, Thin (i k)) → (∀ k, Thin (j k)) →
      ∃ K, ∃ p : Even K X, (∀ k, Thin (p k)) ∧
        Stable p e ∧ Stable p h ∧ Factors i p ∧ Factors j p

theorem ample_subexp (hX : SubexpTerms X) : Ample e h :=
  fun _ _ _ _ hi hj =>
    ⟨X,fun _ => 𝟙 _,fun k => ⟨hX k,.id _⟩,
      fun _ _ => ⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,
      fun k => ⟨_,(hi k).embeds,by simp⟩,
      fun k => ⟨_,(hj k).embeds,by simp⟩⟩

structure Good (d e h : Odd X) : Prop where
  clean : Clean d
  split : Split e h
  ample : Ample e h

structure Window (d e h : Odd X) (i : Even M X) : Prop where
  thin (k) : Thin (i k)
  stable_e : Stable i e
  stable_h : Stable i h
  catchDiff (k ξ) : d k ξ - e k ξ ∈ Set.range (i k.bar)

namespace Window

theorem subexp (w : Window d e h i) : SubexpTerms M := fun k => (w.thin k).subexp

theorem reflects (w : Window d e h i) (k) : Reflects (i k) := (w.thin k).reflects

theorem stable_d (w : Window d e h i) : Stable i d := by
  intro k ξ
  obtain ⟨a,ha⟩ := w.catchDiff k (i k ξ)
  obtain ⟨b,hb⟩ := w.stable_e k ξ
  exact ⟨a+b,by rw [map_add,ha,hb,sub_add_cancel]⟩

theorem chain_d (w : Window d e h i) : Chain (restriction d i) d i :=
  w.stable_d.chain w.reflects

theorem chain_e (w : Window d e h i) : Chain (restriction e i) e i :=
  w.stable_e.chain w.reflects

theorem chain_h (w : Window d e h i) : Chain (restriction h i) h i :=
  w.stable_h.chain w.reflects

theorem good (w : Window d e h i) (b : Good d e h) :
    Good (restriction d i) (restriction e i) (restriction h i) := by
  refine ⟨?_,⟨b.split.square.pull w.chain_e w.reflects,fun k ξ => (w.reflects k.bar.bar).inj ?_⟩,ample_subexp w.subexp⟩
  · refine fun k => ⟨b.clean.square.pull w.chain_d w.reflects k,fun s η l z => ?_⟩
    obtain ⟨x,lx,hx⟩ := (b.clean k).fill (l.map (i k.bar)) (by rw [w.chain_d.app,z,map_zero])
    have : x - d k.bar (h k x) ∈ Set.range (i k) := by
      obtain ⟨a,ha⟩ := w.catchDiff k x
      have : i k.bar (η-a) = e k x := by rw [map_sub,ha,hx,sub_sub_cancel]
      obtain ⟨c,hc⟩ := w.stable_h k.bar (η-a)
      rw [this] at hc
      obtain ⟨p,hp⟩ := w.catchDiff k.bar (h k x)
      exact ⟨c-p,by rw [map_sub,hc,hp,sub_sub_eq_add_sub, b.split.eqn]⟩
    obtain ⟨u,hu⟩ := this
    refine ⟨u,w.reflects k ?_, (w.reflects k.bar).inj ?_⟩
    · rw [hu]; exact lx.sub ((lx.map _).map _)
    · rw [← w.chain_d.app,hu,map_sub,b.clean.square.app k.bar,hx,sub_zero]
  · rw [map_add,← w.chain_h.app,← w.chain_e.app,← w.chain_e.app,← w.chain_h.app,b.split.eqn]

end Window

/-! ## Independence -/

namespace Window

variable {j : Even N X} (w : Window d e h i)
include w

theorem enlarge (t : ∀ k, Thin (j k)) (s : Stable j e) (r : Stable j h)
    (f : Factors i j) : Window d e h j :=
  ⟨t,s,r,fun k ξ =>
    let ⟨_,g⟩ := w.catchDiff k ξ
    let ⟨_,_,a⟩ := f k.bar
    ⟨_,(app_congr a _).trans g⟩⟩

theorem nested [P.Saturated] (v : Window d e h j) (b : Good d e h)
    (f : Factors i j) :
    trace (restriction d j) - trace (restriction e j) =
    trace (restriction d i) - trace (restriction e i) := by
  choose l hl eq using f
  choose K hK q s using fun k => (hl k).cokernel (v.subexp k)
  have chain {d : Odd X} (g : Chain (restriction d i) d i)
      (k : Chain (restriction d j) d j) :
      Chain (restriction d i) (restriction d j) l := fun a => by
    have := (v.reflects a.bar).mono
    rw [← cancel_mono (j a.bar),Category.assoc,← k,
      ← Category.assoc,eq,g,Category.assoc,eq]
  have cd := chain w.chain_d v.chain_d
  have ce := chain w.chain_e v.chain_e
  choose r hr using fun k => (s k).right.desc (restriction d j k ≫ q k.bar) (by
    intro x hx
    obtain ⟨_,rfl⟩ := (s k).range hx
    rw [comp_app,cd.app,(s _).app])
  have hr : Chain (restriction d j) r q := hr
  have er : Chain (restriction e j) r q := by
    intro k
    rw [hr]
    ext x
    obtain ⟨y,a⟩ := w.catchDiff k (j k x)
    rw [v.chain_d.app,v.chain_e.app,← eq,comp_app,← map_sub] at a
    rw [comp_app,comp_app,← sub_eq_zero,← map_sub, ← (v.reflects _).inj a,
      (s _).app]
  rw [trace_seq w.subexp v.subexp hK s (w.good b).clean (v.good b).clean cd hr,
    trace_seq w.subexp v.subexp hK s (w.good b).split.clean (v.good b).split.clean ce er]
  abel

end Window

variable [P.Saturated]

theorem independent (b : Good d e h) {j : Even N X}
    (w : Window d e h i) (v : Window d e h j) :
    trace (restriction d i) - trace (restriction e i) =
      trace (restriction d j) - trace (restriction e j) := by
  obtain ⟨_,_,t,s,r,f,g⟩ := b.ample w.thin v.thin
  have l := w.enlarge t s r f
  exact (w.nested l b f).symm.trans (v.nested l b g)

def relative (d e h : Odd X) : H G := Classical.epsilon fun z =>
  ∃ (M : _) (i : Even M X), Window d e h i ∧ z = trace (restriction d i) - trace (restriction e i)

theorem relative_eq (b : Good d e h) (w : Window d e h i) :
    relative d e h = trace (restriction d i) - trace (restriction e i) := by
  have : ∃ (N : _) (j : Even N X), Window d e h j ∧ relative d e h =
      trace (restriction d j) - trace (restriction e j) :=
    Classical.epsilon_spec (p := fun z =>
      ∃ (M : _) (i : Even M X), Window d e h i ∧ z = trace (restriction d i) - trace (restriction e i))
        ⟨_,M,i,w,rfl⟩
  obtain ⟨_,_,v,hv⟩ := this
  exact hv.trans (independent b v w)

theorem moderate_relative (b : Good d e h) (w : Window d e h i) :
    Moderate (relative d e h) := by
  rw [relative_eq b w]
  exact ((w.good b).clean.moderate w.subexp).sub
    ((w.good b).split.clean.moderate w.subexp)

/-! ## Basic laws -/

theorem relative_full (b : Good d e h) (hX : SubexpTerms X) :
    relative d e h = trace d - trace e := by
  have c (r : Odd X) : Chain r r (fun _ => 𝟙 _) := fun _ => by simp
  have w : Window d e h (fun _ => 𝟙 _) :=
    ⟨fun k => ⟨hX k,.id _⟩,(c _).stable,(c _).stable,fun _ _ => ⟨_,rfl⟩⟩
  rw [relative_eq b w,(c _).restriction w.reflects,(c _).restriction w.reflects]

omit [P.Saturated] in
theorem Good.back (b : Good d e h) : Good (back d) (back e) (back h) where
  clean := b.clean.back
  split := ⟨fun k => b.split.square k.bar,fun k => b.split.eqn k.bar⟩
  ample := by
    intro M N i j hi hj
    obtain ⟨K,p,t,s,r,f,g⟩ := b.ample (M := reverse M) (N := reverse N)
      (i := fun k => i k.bar) (j := fun k => j k.bar) (fun _ => hi _) (fun _ => hj _)
    exact ⟨reverse K,fun k => p k.bar, fun _ => t _,
      fun k => s k.bar, fun k => r k.bar,fun k => f k.bar,fun k => g k.bar⟩

theorem relative_back (b : Good d e h) (w : Window d e h i) :
    relative (back d) (back e) (back h) = -relative d e h := by
  let j : Even (reverse M) (reverse X) := fun k => i k.bar
  have v : Window (back d) (back e) (back h) j :=
    ⟨fun k => w.thin k.bar,fun k => w.stable_e k.bar,fun k => w.stable_h k.bar,
      fun k => w.catchDiff k.bar⟩
  have e₀ : Chain (back (restriction d i)) (back d) j := fun k => w.chain_d k.bar
  have e₁ : Chain (back (restriction e i)) (back e) j := fun k => w.chain_e k.bar
  rw [relative_eq b w,relative_eq b.back v,e₀.restriction v.reflects,e₁.restriction v.reflects,
    trace_back,trace_back]
  abel

theorem relative_iso (b : Good d e h) {Y} {d' e' h' : Odd Y} (b' : Good d' e' h')
    (w : Window d e h i) {f : Even X Y} [∀ k, IsIso (f k)]
    (ef : ∀ k, Embeds (f k))
    (hd : Chain d d' f) (he : Chain e e' f) (hh : Chain h h' f) :
    relative d e h = relative d' e' h' := by
  have v : Window d' e' h' (fun k => i k ≫ f k) := by
    refine ⟨fun k => ⟨w.subexp k,(w.thin k).embeds.comp (ef _)⟩,
      (w.chain_e.comp he).stable,(w.chain_h.comp hh).stable,fun k η => ?_⟩
    obtain ⟨ξ,rfl⟩ := (covers_iso (f k)).surj η
    obtain ⟨_,h⟩ := w.catchDiff k ξ
    exact ⟨_,by rw [comp_app,h,map_sub,hd.app,he.app]⟩
  rw [relative_eq b w,relative_eq b' v,(w.chain_d.comp hd).restriction v.reflects,
    (w.chain_e.comp he).restriction v.reflects]

end

/-! ## Split pairings and ample supports -/

variable {L K X : Idx → Obj G P}

abbrev Term (L : Idx → Obj G P) (k) := (L (Idx.bar k)).prod (L k)

def refD (L : Idx → Obj G P) : Odd (Term L) := fun _ => snd ≫ inl
def refH (L : Idx → Obj G P) : Odd (Term L) := fun _ => fst ≫ inr

@[simp] theorem refD_app (k x) : refD L k x = pair (snd x) 0 := by simp [refD]
@[simp] theorem refH_app (k x) : refH L k x = pair 0 (fst x) := by simp [refH]

theorem refSplit (L : Idx → Obj G P) : Split (refD L) (refH L) where
  square k := by ext; simp
  eqn k ξ := by simp

abbrev termMap (i : Even K L) : Even (Term K) (Term L) :=
  fun k => mapProd (i k.bar) (i k)

theorem ref_chainD (i : Even K L) : Chain (refD K) (refD L) (termMap i) := by
  intro k; ext; simp [termMap]

theorem ref_chainH (i : Even K L) : Chain (refH K) (refH L) (termMap i) := by
  intro k; ext; simp [termMap]

variable {A B M N : Obj G P}

theorem Thin.prod [P.Saturated] {i : Elt M ⟶ Elt A} {j : Elt N ⟶ Elt B}
    (p : Thin i) (q : Thin j) : Thin (mapProd i j) :=
  ⟨p.subexp.prod q.subexp,p.embeds.prod q.embeds⟩

theorem range_prod {i : Elt M ⟶ Elt A} {j : Elt N ⟶ Elt B} {z}
    (h : fst z ∈ Set.range i) (k : snd z ∈ Set.range j) :
    z ∈ Set.range (mapProd i j) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨pair x y,by simp [hx,hy]⟩

theorem ref_window [P.Saturated] {i : Even K L} {d : Odd (Term L)}
    (p : ∀ k, Thin (i k))
    (h : ∀ k ξ, d k ξ - refD L k ξ ∈ Set.range (termMap i k.bar)) :
    Window d (refD L) (refH L) (termMap i) :=
  ⟨fun _ => (p _).prod (p _),(ref_chainD i).stable,(ref_chainH i).stable,h⟩

abbrev rT (d : Odd (Term L)) := relative d (refD L) (refH L)

namespace Slice

abbrev Slices (B : Obj G P) := ∀ i, (B i).Space
abbrev sub (s : Slices B) : Obj G P := ⟨fun i => (s i).obj⟩
abbrev inc (s : Slices B) : Raw (sub s) B := ⟨fun i => (s i).ι⟩

theorem strict (s : Slices B) : (inc s).Strict :=
  Raw.Isometric.strict (fun _ _ _ => rfl)

theorem thin {s : Slices B} (hs : SubexpRank (sub s)) : Thin (inc s).germ :=
  ⟨hs,_,strict s,(strict s).direct⟩

abbrev range (p : Raw A B) : Slices B := fun i => Ban.range (p i)

open Raw
variable [P.Saturated]

theorem rank_range (p : Raw A B) (h : SubexpRank A) : SubexpRank (sub (range p)) :=
  let ⟨_,t⟩ := h
  ⟨_,fun i => (Ban.rk_le_source (p i)).trans (t i)⟩

theorem rank_sup {s t : Slices B} (hs : SubexpRank (sub s)) (ht : SubexpRank (sub t)) :
    SubexpRank (sub (s⊔t)) := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := ht
  refine ⟨p+q,fun i => (Ban.Space.rank_sup_le (s i) (t i)).trans ?_⟩
  rw [Envelope.add_apply,ENNReal.ofReal_add (p.nonneg _) (q.nonneg _)]
  exact add_le_add (hp i) (hq i)

omit [P.Saturated] in
private theorem through (p : Raw A B) (s : Slices B) (h : range p ≤ s) :
    ∃ q, comp q (inc s) = p :=
  ⟨⟨fun i => (s i).lift (p i) (h i)⟩, Raw.ext fun i => (s i).lift_ι _ (h i)⟩

omit [P.Saturated] in
theorem factors {p : Raw M (A.prod B)} {f} (hp : p.Strict) (d : Direct p f)
    {s : Slices A} {t : Slices B}
    (hs : range (p.comp p1) ≤ s) (ht : range (p.comp p2) ≤ t) :
    ∃ v, Embeds v ∧ v ≫ mapProd (inc s).germ (inc t).germ = f := by
  obtain ⟨x,hx⟩ := through _ _ hs
  obtain ⟨y,hy⟩ := through _ _ ht
  have e : (x.lift y).comp ((inc s).prod (inc t)) = p := by
    change lift (x.comp _) (y.comp _) = p
    rw [hx,hy]
    ext; simp
  have a : (x.lift y).Strict := fun _ _ => by
    rw [← (strict s).prod (strict t), ← comp_run,e,hp]
  exact ⟨_,⟨_,a,a.direct⟩,(a.direct.comp ((strict s).direct.prod (strict t).direct)).congr d
    (by rw [e]; intros; rfl)⟩

private theorem enlarge {i : Even X (Term L)} (h : ∀ k, Thin (i k)) :
    ∃ s : ∀ k, Slices (L k), (∀ k, SubexpRank (sub (s k))) ∧
      ∀ t : ∀ k, Slices (L k), s ≤ t →
        Factors i (termMap (fun k => (inc (t k)).germ)) := by
  choose p hp d using fun k => (h k).embeds
  refine ⟨fun k => range ((p k.bar).comp p1) ⊔ range ((p k).comp p2),
    fun k => rank_sup (rank_range _ (h k.bar).subexp) (rank_range _ (h k).subexp),
    fun t ht k => factors (hp k) (d k)
      (le_trans le_sup_left (ht k.bar)) (le_trans le_sup_right (ht k))⟩

end Slice

open Slice

variable [P.Saturated]

theorem refAmple (L : Idx → Obj G P) : Ample (refD L) (refH L) := by
  intro _ _ _ _ h k
  obtain ⟨s,hs,f⟩ := enlarge h
  obtain ⟨t,ht,g⟩ := enlarge k
  let u := s ⊔ t
  have hu (k) : Thin (inc (u k)).germ := thin (rank_sup (hs k) (ht k))
  let v : Even (fun k => sub (u k)) L := fun k => (inc (u k)).germ
  exact ⟨_,termMap v,fun k => (hu k.bar).prod (hu k),
    (ref_chainD v).stable,(ref_chainH v).stable, f u le_sup_left, g u le_sup_right⟩

theorem Clean.good {d : Odd (Term L)} (b : Clean d) : Good d (refD L) (refH L) :=
  ⟨b,refSplit L,refAmple L⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
