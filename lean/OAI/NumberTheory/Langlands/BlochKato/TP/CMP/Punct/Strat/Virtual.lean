module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Return
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Loc
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraStone

/-!
# Virtual filtered modules and descent

For a constant filtered module, surfacing submodule of the
transfer (finite-depth-bounded inputs) modulo the infinitely
deep. Under Stone and finite-window length hypotheses, a
split additive retraction reflects into the native value.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Filter Return
open scoped ENNReal

/-- Descending exhaustive filtration. -/
structure Strat (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] where
  tail : ℝ → Submodule E.R X
  anti : Antitone tail
  all (x : X) : ∃ a, x ∈ tail a

namespace Strat

variable {E : Point} {I : Type} {u : Ultrafilter I} {κ : I → Cardinal.{0}}
  (T : Point.Transfer (fun _ => E) u (fun _ => 1) κ)
  {X : Type} [AddCommGroup X] [Module E.R X] {Y : Type} [AddCommGroup Y] [Module E.R Y]
  (F : Strat E X) (G : Strat E Y)

/-- Stone tails and enough finite windows for descent. -/
structure Ready : Prop where
  solid (a) : Solid (F.tail a)
  finite (a b) : wt ((F.tail a).map (F.tail b).mkQ) ≠ ⊤
  sep (x) : (∀ a, x ∈ F.tail a) → x = 0

theorem loc (sol : ∀ a, Solid (F.tail a)) : Loc E X :=
  Loc.of_cover _ sol F.anti.directed_le F.all

theorem receives (p : Submodule E.R Y) (hy : Solid p)
    (f : Y →ₗ[E.R] X) : ∃ a, p ≤ (F.tail a).comap f := by
  rcases hy.compact with z|⟨y,e⟩
  · have : (0 : Y) ∈ (∅ : Set Y) := z ▸ p.zero_mem
    contradiction
  obtain ⟨a,ha⟩ := F.all (f y)
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨m,rfl⟩ := show x ∈ MulAction.orbit E.M y from e.symm ▸ hx
  exact ((F.tail a).comap f).smul_mem (E.of m) ha

theorem receives_stone (hy : E.Stone Y) (f : Y →ₗ[E.R] X) :
    ∃ a, ∀ y, f y ∈ F.tail a :=
  (F.receives ⊤ (solid_top_iff.mpr hy) f).imp (fun _ h _ => h trivial)

def Cont (f : X →ₗ[E.R] Y) :=
  ∀ b, ∃ a, F.tail a ≤ (G.tail b).comap f

theorem Ready.reflect {F} (h : Ready (E := E) (X := X) F) (s : Split T) (a) :
    s.Reflects (F.tail a) := by
  have := F.loc h.solid
  let Q (b) := (F.tail b).mkQ
  let Y (b) := (F.tail a).map (Q b)
  let f (b) : F.tail a →ₗ[E.R] Y b := (Q b).restrict (fun x hx => ⟨x,hx,rfl⟩)
  refine s.countable (h.solid a).stone (fun n => f n) (fun n => ?_) ?_
  · have := (h.solid n).shut.quotient
    exact s.finite ((h.solid a).map (Q n)).stone (h.finite a n)
  · intro x hx
    refine Subtype.ext (h.sep x (fun b => ?_))
    obtain ⟨n,hn⟩ := exists_nat_gt b
    exact F.anti hn.le ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val (hx n)))

/-- Transferred tails. -/
def strata (a) := T.submodule (fun _ => F.tail a)

def inc (a) := map T (F.tail a).subtype

theorem strata_anti : Antitone (F.strata T) :=
  fun _ _ h => T.submodule_mono (.of_forall fun _ => F.anti h)

theorem strata_range (a) : F.strata T a = (F.inc T a).range := by
  simpa [strata,inc] using T.submodule_range (fun _ => (F.tail a).subtype)

theorem strata_map {a b} {f : X →ₗ[E.R] Y} (h : F.tail a ≤ (G.tail b).comap f) :
    F.strata T a ≤ (G.strata T b).comap (map T f) :=
  (T.submodule_mono (.of_forall fun _ => h)).trans (T.submodule_comap _ _).le

/-- Intersection of all transferred tails. -/
def deep := ⨅ a, F.strata T a

theorem deep_le (a) : F.deep T ≤ F.strata T a := iInf_le _ _

theorem deep_map {f} (h : F.Cont G f) : F.deep T ≤ (G.deep T).comap (map T f) := by
  intro x hx
  rw [Submodule.mem_comap,deep,Submodule.mem_iInf]
  exact fun b => (h b).elim (fun a g => F.strata_map T G g (F.deep_le T a hx))

abbrev Space := (Obj T X) ⧸ F.deep T

abbrev front := (F.deep T).mkQ

def send {f} (h : F.Cont G f) : F.Space T →ₗ[T.target.R] G.Space T :=
  Submodule.mapQ _ _ _ (F.deep_map T G h)

theorem send_front {f} (h : F.Cont G f) (x) :
    F.send T G h (F.front T x) = G.front T (map T f x) := rfl

/-- Transferred virtual tail within space. -/
def pool (a) := (F.strata T a).map (F.front T)

def sea := ⨆ a, F.pool T a

theorem pool_anti : Antitone (F.pool T) :=
  fun _ _ h => Submodule.map_mono (F.strata_anti T h)

theorem front_mem (a x) : F.front T x ∈ F.pool T a ↔ x ∈ F.strata T a := by
  rw [pool,← Submodule.mem_comap,Submodule.comap_map_eq_self]
  rw [Submodule.ker_mkQ]
  exact F.deep_le T a

theorem pool_sea (a) : F.pool T a ≤ F.sea T := le_iSup _ _

theorem mem_sea (x) : x ∈ F.sea T ↔ ∃ a, x ∈ F.pool T a :=
  Submodule.mem_iSup_of_directed _ (F.pool_anti T).directed_le

theorem sep (x) (h : ∀ a, x ∈ F.pool T a) : x = 0 := by
  obtain ⟨x,rfl⟩ := (F.deep T).mkQ_surjective x
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((Submodule.mem_iInf _).mpr (fun a => (F.front_mem T a x).mp (h a)))

theorem send_pool {a b f} (h : F.Cont G f) (g : F.tail a ≤ (G.tail b).comap f) :
    F.pool T a ≤ (G.pool T b).comap (F.send T G h) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (G.front_mem T _ _).mpr (F.strata_map T G g hx)

theorem send_sea (sol : ∀ a, Solid (F.tail a)) {f} (h : F.Cont G f) :
    F.sea T ≤ (G.sea T).comap (F.send T G h) := by
  refine iSup_le (fun a => ?_)
  obtain ⟨b,g⟩ := G.receives _ (sol a) f
  exact (F.send_pool T G h g).trans (Submodule.comap_mono (G.pool_sea T b))

/-- Virtualize maps to native module. -/
def emit (f : Y →ₗ[E.R] X) : Obj T Y →ₗ[T.target.R] F.Space T :=
  (F.front T).comp (map T f)

theorem emit_pool {a} (f : Y →ₗ[E.R] X) (g : ∀ y, f y ∈ F.tail a) (x) :
    F.emit T f x ∈ F.pool T a := by
  apply (F.front_mem T _ _).mpr
  apply T.mem_submodule.mpr
  filter_upwards [map_rep T f x] with ω e
  rw [e]; exact g _

theorem emit_sea (hy : E.Stone Y) (f : Y →ₗ[E.R] X) (x) :
    F.emit T f x ∈ F.sea T :=
  (F.receives_stone hy f).elim fun _ g => F.pool_sea T _ (F.emit_pool T f g x)

theorem emit_range (a) : (F.emit T (F.tail a).subtype).range = F.pool T a := by
  rw [pool,F.strata_range,emit,LinearMap.range_comp]; rfl

theorem inc_injective (a) : Injective (F.inc T a) := by
  intro x y e
  apply T.ext
  filter_upwards [map_rep T (F.tail a).subtype x, map_rep T (F.tail a).subtype y] with ω hx hy
  exact Subtype.ext ((hx.symm.trans (congrArg (fun z => T.rep z ω) e)).trans hy)

variable {Z : Type} [AddCommGroup Z] [Module E.R Z]

theorem emit_comp (f : Y →ₗ[E.R] X) (g : Z →ₗ[E.R] Y) (x) :
    F.emit T (f.comp g) x = F.emit T f (map T g x) :=
  congrArg (F.front T) (map_comp T f g x)

theorem send_emit {f} (h : F.Cont G f) (g : Z →ₗ[E.R] X) (x) :
    F.send T G h (F.emit T g x) = G.emit T (f.comp g) x :=
  (G.emit_comp T f g x).symm

variable {T} (s : Split T)

/-- Split additive inclusion. -/
def up : X →+ F.Space T :=
  (F.front T).toAddMonoidHom.comp s.up

theorem send_up {f} (h : F.Cont G f) (x) :
    F.send T G h (F.up s x) = G.up s (f x) :=
  congrArg (G.front T) (s.map_up f x)

/-- The returned graph on a single tail. -/
def Echo (a : ℝ) (x : F.Space T) (y : X) :=
  ∃ v z, F.emit T (F.tail a).subtype v = x ∧
    s.rel (F.tail a) v z ∧ z.val = y

def Recall (x y) := ∃ a, F.Echo s a x y

theorem echo_emit {a} (f : Y →ₗ[E.R] X) (hf : ∀ y, f y ∈ F.tail a)
    {v y} (r : s.rel Y v y) : F.Echo s a (F.emit T f v) (f y) :=
  let g := f.codRestrict _ hf
  ⟨_,_, (F.emit_comp T (F.tail a).subtype g v).symm,s.maximal.1.map g r,rfl⟩

theorem recall_emit (hy : E.Stone Y) (f : Y →ₗ[E.R] X)
    {v y} (r : s.rel Y v y) : F.Recall s (F.emit T f v) (f y) :=
  (F.receives_stone hy f).imp (fun _ hf => F.echo_emit s f hf r)

theorem echo_up {a x} (h : x ∈ F.tail a) : F.Echo s a (F.up s x) x :=
  let z : F.tail a := ⟨x,h⟩
  ⟨s.up z,z,congrArg (F.front T) (s.map_up (F.tail a).subtype z),s.maximal.1.enter z,rfl⟩

theorem recall_up (x) : F.Recall s (F.up s x) x :=
  (F.all x).imp (fun _ => F.echo_up s)

variable {F s} {a b : ℝ} {x x' : F.Space T} {y y' : X}

theorem Echo.pool : F.Echo s a x y → x ∈ F.pool T a := by
  rintro ⟨v,_,rfl,_⟩
  exact F.emit_pool T _ (fun x => x.prop) v

theorem Recall.sea (h : F.Recall s x y) : x ∈ F.sea T :=
  h.elim fun _ e => F.pool_sea T _ e.pool

theorem Echo.le (p : a ≤ b) : F.Echo s b x y → F.Echo s a x y := by
  rintro ⟨v,z,rfl,r,rfl⟩
  exact F.echo_emit s _ (fun z => F.anti p z.prop) r

theorem Echo.sub : F.Echo s a x y → F.Echo s a x' y' → F.Echo s a (x-x') (y-y') := by
  rintro ⟨v,z,rfl,r,rfl⟩ ⟨v',z',rfl,r',rfl⟩
  exact ⟨_,_,map_sub _ v v',s.maximal.1.sub r r',rfl⟩

theorem Recall.sub : F.Recall s x y → F.Recall s x' y' → F.Recall s (x-x') (y-y') := by
  rintro ⟨a,e⟩ ⟨b,f⟩
  exact ⟨min a b,(e.le (min_le_left ..)).sub (f.le (min_le_right ..))⟩

theorem Recall.send (e : F.Recall s x y) (sol : ∀ a, Solid (F.tail a)) {f} (h : F.Cont G f) :
    G.Recall s (F.send T G h x) (f y) := by
  obtain ⟨a,v,z,rfl,r,rfl⟩ := e
  rw [F.send_emit T G]
  exact G.recall_emit s (sol a).stone _ r

namespace Ready

variable (s) (h : F.Ready)
include h

theorem total (hx : x ∈ F.sea T) : ∃ y, F.Recall s x y := by
  obtain ⟨a,ha⟩ := (F.mem_sea T x).mp hx
  rw [← F.emit_range T a] at ha
  obtain ⟨v,rfl⟩ := ha
  obtain ⟨z,r⟩ := (h.reflect T s a).total v
  exact ⟨z.val,a,v,z,rfl,r,rfl⟩

theorem tail (r : F.Recall s x y) (hx : x ∈ F.pool T a) : y ∈ F.tail a := by
  obtain ⟨b,e⟩ := r
  obtain ⟨v,z,rfl,r,rfl⟩ := e.le (min_le_right a b)
  have m : F.inc T (min a b) v ∈ F.strata T a := (F.front_mem T _ _).mp hx
  rw [F.strata_range] at m
  obtain ⟨v',hv'⟩ := m
  let f := Submodule.inclusion (F.anti (min_le_left a b))
  have e : map T f v' = v := F.inc_injective T (min a b)
    ((map_comp T (F.tail _).subtype f v').symm.trans hv')
  obtain ⟨z',r'⟩ := (h.reflect T s a).total v'
  have w := s.maximal.1.map f r'
  rw [e] at w
  rw [s.maximal.1.unique (h.solid _).stone r w]
  exact z'.prop

theorem unique (r : F.Recall s x y) (r' : F.Recall s x y') : y = y' :=
  sub_eq_zero.mp (h.sep _ (fun _ => h.tail s (r.sub r') (by simp)))

def down : F.sea T →+ X where
  toFun x := (h.total s x.prop).choose
  map_zero' := h.unique s (h.total s ((F.sea T).zero_mem)).choose_spec (by simpa using F.recall_up s 0)
  map_add' x y := by
    rw [← sub_eq_iff_eq_add]
    exact h.unique s (show F.Recall s x.val _ from by
      simpa using (h.total s (x+y).prop).choose_spec.sub (h.total s y.prop).choose_spec)
      (h.total s x.prop).choose_spec

theorem recall (x : F.sea T) : F.Recall s x.val (h.down s x) := (h.total s x.prop).choose_spec

end Ready

variable (F T)

section
variable (h : T.Full (fun _ => X))
include h

theorem solid_strata (a) : Solid (F.strata T a) :=
  h.stone.submodule (by
    unfold strata
    rw [T.coe_submodule]
    exact h.compact (.of_forall fun _ => E.stable_submodule _))

theorem solid_deep : Solid (F.deep T) := by
  let := Loc.of_stone (E := T.target) (X := Obj T X) h.stone
  exact solid_iInf (F.solid_strata T h)

theorem space_stone : T.target.Stone (F.Space T) :=
  h.stone.module_quotient (F.solid_deep T h).compact

theorem solid_pool (a) : Solid (F.pool T a) :=
  letI := Loc.of_stone (F.space_stone T h)
  (F.solid_strata T h a).map _

end
end Strat
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
