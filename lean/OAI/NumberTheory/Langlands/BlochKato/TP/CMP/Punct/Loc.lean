module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.Basic.ENNReal.Operations

/-!
# Going beyond Stone

A locally Stone module is a directed union of Stone modules. Here we develop
"solid" (Stone) and "shut" (testing compact on each piece) submodules.
No set-theoretic topology on points is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open scoped ENNReal

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

/-- Compact piece. -/
def Solid (p : Submodule E.R X) : Prop := E.Stone p

/-- Local closedness on all Stone probes. -/
def Shut (p : Submodule E.R X) : Prop :=
  ∀ ⦃Y : Type⦄ [AddCommGroup Y] [Module E.R Y], E.Stone Y → ∀ f : Y →ₗ[E.R] X,
    E.Compact ((p.comap f) : Set Y)

/-- Directed union of Stone modules. Two elements suffice as compact pieces
have a generator as orbit. -/
class Loc (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] : Prop where
  cover (x y : X) : ∃ p : Submodule E.R X, Solid p ∧ x ∈ p ∧ y ∈ p

variable {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable {p q r : Submodule E.R X} {a : Submodule E.R Y}

theorem Solid.stone (h : Solid p) : E.Stone p := h

theorem Solid.compact (h : Solid p) : E.Compact (p : Set X) := by
  simpa using h.stone.linear_range p.subtype

theorem solid_top_iff : Solid (⊤ : Submodule E.R X) ↔ E.Stone X := by
  refine ⟨fun h => ?_, fun h => h.submodule h.compact⟩
  exact h.stone.of_bijective (E.equivar_linearMap
    (Submodule.topEquiv (R := E.R) (M := X)).symm.toLinearMap)
    Submodule.topEquiv.symm.bijective

theorem Loc.of_stone (h : E.Stone X) : Loc E X :=
  ⟨fun _ _ => ⟨⊤, solid_top_iff.mpr h, trivial, trivial⟩⟩

theorem Loc.of_cover {ι : Type*} (u : ι → Submodule E.R X)
    (hu : ∀ i, Solid (u i)) (hd : Directed (· ≤ ·) u) (hc : ∀ x, ∃ i, x ∈ u i) :
    Loc E X where
  cover x y := by
    obtain ⟨i, hi⟩ := hc x
    obtain ⟨j, hj⟩ := hc y
    obtain ⟨k, hk, hk'⟩ := hd i j
    exact ⟨_, hu k, hk hi, hk' hj⟩

theorem Solid.loc (h : Solid p) : Loc E p := Loc.of_stone h

theorem solid_bot : Solid (⊥ : Submodule E.R X) :=
  Point.Stone.subsingleton

private theorem gen (h : E.Compact (p : Set X)) :
    ∃ x, MulAction.orbit E.M x = (p : Set X) :=
  h.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, p.zero_mem⟩)

private theorem lift (hp : E.Compact (p : Set X)) (h : p ≤ q) :
    E.Compact ((p.comap q.subtype) : Set q) := by
  obtain ⟨x, hx⟩ := gen hp
  have hx' : x ∈ (p : Set X) := hx ▸ ⟨1, one_smul _ x⟩
  let y : q := ⟨x, h hx'⟩
  refine .inr ⟨y, Set.ext fun z => ?_⟩
  change _ ↔ (z : X) ∈ (p : Set X)
  rw [← hx]
  exact ⟨fun ⟨m, hm⟩ => ⟨m, congrArg Subtype.val hm⟩,
    fun ⟨m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩

private theorem both [Loc E X]
    (hp : E.Compact (p : Set X)) (hq : E.Compact (q : Set X)) :
    ∃ r, Solid r ∧ p ≤ r ∧ q ≤ r := by
  obtain ⟨x, hx⟩ := gen hp
  obtain ⟨y, hy⟩ := gen hq
  obtain ⟨r, hr, hx', hy'⟩ := Loc.cover (E := E) x y
  refine ⟨r, hr, ?_, ?_⟩
  · exact show (p : Set X) ⊆ _ from hx ▸ hr.compact.stable.orbit_subset hx'
  · exact show (q : Set X) ⊆ _ from hy ▸ hr.compact.stable.orbit_subset hy'

theorem solid_iff [Loc E X] : Solid p ↔ E.Compact (p : Set X) := by
  refine ⟨Solid.compact, fun hp => ?_⟩
  obtain ⟨r, hr, h, _⟩ := both hp hp
  refine hr.stone.sub (E.equivar_linearMap (Submodule.inclusion h))
    (Submodule.inclusion_injective h) ?_
  change E.Compact (LinearMap.range (Submodule.inclusion h) : Set r)
  rw [Submodule.range_inclusion]
  exact lift hp h

theorem Solid.map [Loc E Y] (hp : Solid p) (f : X →ₗ[E.R] Y) : Solid (p.map f) :=
  solid_iff.mpr (hp.compact.map f)

theorem solid_range [Loc E Y] (h : E.Stone X) (f : X →ₗ[E.R] Y) : Solid f.range :=
  solid_iff.mpr (h.linear_range f)

theorem Solid.shut [Loc E X] (hp : Solid p) : Shut p := by
  intro Z _ _ h f
  obtain ⟨r, hr, hp', hf⟩ := both hp.compact (h.linear_range f)
  exact h.comap hr.stone (lift hp.compact hp') (f.codRestrict r (fun x => hf ⟨_, rfl⟩))

theorem shut_bot [Loc E X] : Shut (⊥ : Submodule E.R X) :=
  solid_bot.shut

theorem shut_top : Shut (⊤ : Submodule E.R X) :=
  fun _ _ _ h _ => h.compact

theorem Shut.comap (ha : Shut a) (f : X →ₗ[E.R] Y) : Shut (a.comap f) :=
  fun _ _ _ h g => ha h (f.comp g)

theorem shut_ker [Loc E Y] (f : X →ₗ[E.R] Y) : Shut f.ker := shut_bot.comap f

theorem Shut.inf (hp : Shut p) (hq : Shut q) : Shut (p ⊓ q) :=
  fun _ _ _ h g => h.inter (hp h g) (hq h g)

theorem shut_iInf {ι : Sort*} {u : ι → Submodule E.R X} (h : ∀ i, Shut (u i)) :
    Shut (⨅ i, u i) := by
  intro Z _ _ hz f
  rw [Submodule.comap_iInf]
  exact hz.iInf (fun i => h i hz f)

theorem Shut.solid (hp : Shut p) (hq : Solid q) (h : p ≤ q) : Solid p := by
  refine hq.stone.sub (E.equivar_linearMap (Submodule.inclusion h))
    (Submodule.inclusion_injective h) ?_
  change E.Compact (LinearMap.range (Submodule.inclusion h) : Set q)
  rw [Submodule.range_inclusion]
  exact hp hq.stone _

theorem Solid.inf [Loc E X] (hp : Solid p) (hq : Shut q) : Solid (p ⊓ q) :=
  (hp.shut.inf hq).solid hp inf_le_left

theorem solid_iInf [Loc E X] {ι : Sort*} [Nonempty ι]
    {u : ι → Submodule E.R X} (h : ∀ i, Solid (u i)) : Solid (⨅ i, u i) :=
  (shut_iInf fun i => (h i).shut).solid (h (Classical.arbitrary _)) (iInf_le _ _)

theorem Shut.prod (hp : Shut p) (ha : Shut a) : Shut (p.prod a) :=
  (hp.comap (LinearMap.fst E.R X Y)).inf (ha.comap (LinearMap.snd E.R X Y))

theorem Solid.prod (hp : Solid p) (ha : Solid a) : Solid (p.prod a) := by
  let e (x : p.prod a) : p × a := (⟨_, x.2.1⟩, ⟨_, x.2.2⟩)
  exact (hp.stone.prod ha.stone).of_bijective (f := e) (fun _ _ => rfl)
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun x => ⟨(x.1, x.2), x.1.2, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩)

instance [Loc E X] [Loc E Y] : Loc E (X × Y) where
  cover x y := by
    obtain ⟨p, hp, hx, hy⟩ := Loc.cover (E := E) x.1 y.1
    obtain ⟨a, ha, hx', hy'⟩ := Loc.cover (E := E) x.2 y.2
    exact ⟨_, hp.prod ha, ⟨hx, hx'⟩, hy, hy'⟩

private theorem solid_image (h : E.Stone X) (f : X →ₗ[E.R] Y)
    (hf : E.Compact (f.ker : Set X)) : Solid f.range := by
  exact h.of_ker f.rangeRestrict (LinearMap.surjective_rangeRestrict _) (by simpa)

theorem Loc.of_surjective [Loc E X] (f : X →ₗ[E.R] Y)
    (hf : Function.Surjective f) (h : Shut f.ker) : Loc E Y where
  cover x y := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    obtain ⟨p, hp, ha, hb⟩ := Loc.cover (E := E) a b
    exact ⟨_, solid_image hp.stone (f.comp p.subtype) (h hp.stone _),
      ⟨⟨a,ha⟩, rfl⟩, ⟨b,hb⟩, rfl⟩

theorem Shut.quotient [Loc E X] (hp : Shut p) : Loc E (X ⧸ p) :=
  Loc.of_surjective p.mkQ p.mkQ_surjective (by simpa)

theorem solid_of_map (f : X →ₗ[E.R] Y) (hf : Function.Injective f)
    (h : Solid (p.map f)) : Solid p :=
  h.stone.of_bijective (E.equivar_linearMap (p.equivMapOfInjective f hf).toLinearMap)
    (p.equivMapOfInjective f hf).bijective

theorem Shut.loc [Loc E X] (hp : Shut p) : Loc E p where
  cover x y := by
    obtain ⟨r, hr, hx, hy⟩ := Loc.cover (E := E) (x : X) y
    refine ⟨r.comap p.subtype, solid_of_map p.subtype p.subtype_injective ?_, hx, hy⟩
    rw [Submodule.map_comap_subtype, inf_comm]
    exact hr.inf hp

theorem Solid.sup [Loc E X] (hp : Solid p) (hq : Solid q) : Solid (p ⊔ q) := by
  simpa [LinearMap.range_coprod] using
    solid_range (hp.stone.prod hq.stone) (p.subtype.coprod q.subtype)

theorem Shut.sup [Loc E X] (hp : Shut p) (hq : Solid q) : Shut (p ⊔ q) := by
  have := hp.quotient
  rw [sup_comm]
  simpa [Submodule.comap_map_eq] using (hq.map p.mkQ).shut.comap p.mkQ

theorem map_iInf_of_solid [Loc E Y] {ι : Type}
    (f : X →ₗ[E.R] Y) (u : ι → Submodule E.R X)
    (hu : ∀ i, Shut (u i)) (hb : ∃ i, Solid (u i)) (hd : Directed (· ≥ ·) u) :
    (⨅ i, u i).map f = ⨅ i, (u i).map f := by
  refine le_antisymm (le_iInf fun i => Submodule.map_mono (iInf_le u i)) ?_
  intro y hy
  rw [Submodule.mem_iInf] at hy
  obtain ⟨j, hj⟩ := hb
  have : Nonempty ι := ⟨j⟩
  let p := u j
  let F : p →ₗ[E.R] p.map f := (f.comp p.subtype).codRestrict _ (fun x => ⟨_, x.2, rfl⟩)
  let V i : Set p := {x | x.val ∈ u i}
  have hv (i) : E.Compact (V i) := hu i hj.stone p.subtype
  have hdir : Directed (· ⊇ ·) V := fun i k =>
    (hd i k).imp fun _ h => ⟨fun _ => @h.1 _, fun _ => @h.2 _⟩
  have hm : (⟨y, hy j⟩ : p.map f) ∈ F '' ⋂ i, V i := by
    rw [hj.stone.image_iInter (hj.map f).stone (E.equivar_linearMap F) hdir hv]
    apply Set.mem_iInter.mpr
    intro i
    obtain ⟨k, hk, hk'⟩ := hd j i
    obtain ⟨x, hx, hx'⟩ := hy k
    exact ⟨⟨x, hk hx⟩, hk' hx, Subtype.ext hx'⟩
  obtain ⟨x, hx, hx'⟩ := hm
  exact ⟨x, by change x.1 ∈ ⨅ i, u i; rw [Submodule.mem_iInf]; exact fun i => Set.mem_iInter.mp hx i,
    congrArg Subtype.val hx'⟩

theorem sup_iInf_of_solid [Loc E X] {ι : Type}
    (hp : Shut p) (u : ι → Submodule E.R X)
    (hu : ∀ i, Shut (u i)) (hb : ∃ i, Solid (u i)) (hd : Directed (· ≥ ·) u) :
    p ⊔ (⨅ i, u i) = ⨅ i, p ⊔ u i := by
  have := hp.quotient
  simpa [Submodule.comap_iInf, Submodule.comap_map_eq, sup_comm] using
    congrArg (Submodule.comap p.mkQ) (map_iInf_of_solid p.mkQ u hu hb hd)

/-- Local closure generated. -/
def shut (p : Submodule E.R X) : Submodule E.R X := ⨅ q, ⨅ (_ : Shut q ∧ p ≤ q), q

theorem le_shut : p ≤ shut p :=
  le_iInf₂ (fun _ h => h.2)

theorem Shut.min (hq : Shut q) (h : p ≤ q) : shut p ≤ q :=
  iInf₂_le q ⟨hq, h⟩

theorem shut_shut : Shut (shut p) :=
  shut_iInf fun _ => shut_iInf fun h => h.1

theorem shut_mono (h : p ≤ q) : shut p ≤ shut q :=
  shut_shut.min (h.trans le_shut)

theorem map_shut_le (p : Submodule E.R X) (f : X →ₗ[E.R] Y) :
    (shut p).map f ≤ shut (p.map f) :=
  Submodule.map_le_iff_le_comap.mpr ((shut_shut.comap f).min
    (Submodule.map_le_iff_le_comap.mp le_shut))

theorem shut_bounded [Loc E X] (hq : Solid q) (h : p ≤ q) : Solid (shut p) :=
  shut_shut.solid hq (hq.shut.min h)

theorem map_shut [Loc E Y] (hp : Solid (shut p)) (f : X →ₗ[E.R] Y) :
    (shut p).map f = shut (p.map f) :=
  le_antisymm (map_shut_le ..) ((hp.map f).shut.min (Submodule.map_mono le_shut))

/-- Length notation for pieces. -/
def wt (p : Submodule E.R X) : ℝ≥0∞ := E.length p

theorem wt_mono (h : p ≤ q) : wt p ≤ wt q := E.length_mono h

@[simp] theorem wt_bot : wt (⊥ : Submodule E.R X) = 0 := E.length_bot

theorem wt_map_add (p : Submodule E.R X) (f : X →ₗ[E.R] Y) :
    wt (p.map f) + wt (p ⊓ f.ker) = wt p :=
  E.length_map_add_length ..

theorem wt_map_le (p : Submodule E.R X) (f : X →ₗ[E.R] Y) :
    wt (p.map f) ≤ wt p := E.length_map_le ..

theorem wt_map (p : Submodule E.R X) (f : X →ₗ[E.R] Y) (h : Disjoint p f.ker) :
    wt (p.map f) = wt p := by
  simpa [disjoint_iff.mp h] using wt_map_add p f

@[simp] theorem wt_comap_subtype (p q : Submodule E.R X) :
    wt (p.comap q.subtype) = wt (q ⊓ p) := by
  rw [← wt_map _ q.subtype (by simp), Submodule.map_comap_subtype]

theorem wt_sup_add (p q : Submodule E.R X) :
    wt (p ⊔ q) + wt (p ⊓ q) = wt p + wt q :=
  E.length_sup_add_length_inf p q

theorem wt_sup (h : Disjoint p q) : wt (p ⊔ q) = wt p + wt q := by
  simpa [disjoint_iff.mp h] using wt_sup_add p q

variable [Loc E X]

theorem Shut.close (hp : Shut p) : E.close p = p := by
  refine le_antisymm (fun x hx => ?_) (E.le_close p)
  obtain ⟨q, hq, h, _⟩ := Loc.cover (E := E) x x
  have e := hq.stone.close_eq (hp hq.stone q.subtype)
  rw [E.close_comap] at e
  exact show (⟨x, h⟩ : q) ∈ p.comap q.subtype by rw [← e]; exact hx

theorem Shut.eq_of_wt (hp : Shut p) (hf : wt p < ⊤) (h : p ≤ q) (hw : wt q ≤ wt p) :
    p = q := by
  have hcost := E.h_add_length h
  have z := (ENNReal.add_le_add_iff_left hf.ne).mp
    (show wt p + E.h (q : Set X) p ≤ wt p + 0 by
      unfold wt; rwa [add_zero, add_comm, hcost])
  exact le_antisymm h (((E.le_close_iff).mpr (le_bot_iff.mp z)).trans hp.close.le)

@[simp] theorem wt_eq_zero : wt p = 0 ↔ p = ⊥ :=
  ⟨fun hw => (shut_bot.eq_of_wt (by simp) bot_le (by simp [hw])).symm, by rintro rfl; simp⟩

theorem shut_close (hf : wt p < ⊤) : shut p = E.close p := by
  refine le_antisymm (Shut.min ?_ (E.le_close p))
    ((E.close_mono le_shut).trans shut_shut.close.le)
  intro Y _ _ hy f
  have h := solid_range hy f
  have hh : wt (p.comap f.range.subtype) < ⊤ := by
    rw [wt_comap_subtype]; exact (wt_mono inf_le_right).trans_lt hf
  have hc := h.stone.compact_close hh.ne
  rw [E.close_comap] at hc
  exact hy.comap h.stone hc f.rangeRestrict

@[simp] theorem wt_shut (p : Submodule E.R X) : wt (shut p) = wt p := by
  rcases lt_or_eq_of_le (show wt p ≤ ⊤ from le_top) with h|h
  · rw [shut_close h]
    exact E.length_close p
  · exact le_antisymm (by rw [h]; exact le_top) (wt_mono le_shut)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
