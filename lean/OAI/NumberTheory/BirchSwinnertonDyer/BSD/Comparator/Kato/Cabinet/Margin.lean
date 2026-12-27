module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# Marginal data at a finite place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open CategoryTheory Filter Common Simplex
open BSDSpec.Kato (Γ Shelf)
open Nat (Primes)

variable {p q : Primes} {R : Type} [CommRing R] {M N : CRep R Γ} {n : ℕ}

lemma I_le : I q ≤ D q := (ratPlace q).inertia_le_decomp

lemma loc_D (q : Primes) (h : GroupAt q) : loc q h ∈ D q := ⟨h,rfl⟩

lemma loc_I (q : Primes) {h} (hh : h ∈ inertia q) : loc q h ∈ I q := ⟨h,hh,rfl⟩

lemma sliced (q : Primes) :
    ∃ r : C(Γ, GroupAt q), (∀ x h, r (x * loc q h) = r x * h) ∧ (∀ h, r (loc q h) = h) := by
  obtain ⟨r,hr,e⟩ := exists_slice (loc q) (ratPlace q).loc_injective
  exact ⟨r,e,fun h => by simpa [hr] using e 1 h⟩

lemma Fixed.spinD {b : Col M n} (hb : Fixed (I q) b) {g : Γ} (hg : g ∈ D q) :
    Fixed (I q) (spin M g b) := by
  intro h hh
  have e := Subgroup.mem_normalizer_iff''.mp ((ratPlace q).decomp_le_normalizer_inertia hg) h
  rw [← spin_mul, show h*g = g * (g⁻¹*h*g) by group, spin_mul, hb _ (e.mp hh)]

def bySub {A : Type*} [AddCommGroup A] (P : A → Prop) (h : P 0)
    (s : ∀ x y, P x → P y → P (x-y)) : AddSubgroup A where
  carrier := {x | P x}
  zero_mem' := h
  neg_mem' hx := by simpa using s 0 _ h hx
  add_mem' hx hy := by simpa using s _ _ hx (s 0 _ h hy)

def indent (M : CRep R Γ) (q : Primes) : AddSubgroup (Col M 1) :=
  bySub (fun b => ∃ c, Fixed (I q) c ∧ step c = b)
    ⟨0,fixed_zero,map_zero _⟩ (by
      rintro _ _ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
      exact ⟨_,hc.sub hd,map_sub ..⟩)

/-- Margin notes: degree-one columns modulo changes by boundaries of I-invariants.
Only representable notes (`Tracks`) will enter Q. -/
abbrev Note (M : CRep R Γ) (q : Primes) := Col M 1 ⧸ indent M q

def jot (q : Primes) : Col M 1 →+ Note M q := QuotientAddGroup.mk' _

variable {a b : Col M 1} {x y : Note M q} {z t : Col M 2}

lemma jot_zero : jot q b = 0 ↔ ∃ c, Fixed (I q) c ∧ step c = b :=
  QuotientAddGroup.eq_zero_iff _

lemma jot_eq : jot q a = jot q b ↔ ∃ c, Fixed (I q) c ∧ step c = a - b := by
  rw [← sub_eq_zero, ← map_sub, jot_zero]

lemma jot_test (ha : Fixed (I q) a) (hb : Fixed (I q) b) (h : step a = step b) :
    jot q a = jot q b ↔
      ∃ v, ∀ g ∈ inertia q, a ![1,(loc q g)⁻¹] - b ![1,(loc q g)⁻¹] = M.ρ (loc q g) v - v := by
  rw [jot_eq, has_primitive_iff (ha.sub hb) (by rw [map_sub,h,sub_self])]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,fun _ hg => hv _ (loc_I q hg)⟩
  · rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact hv g hg

lemma jot_step {c : Col M 0} (h : Fixed (I q) c) : jot q (step c) = 0 :=
  jot_zero.mpr ⟨c,h,rfl⟩

def turn {g : Γ} (h : g ∈ D q) : Note M q →+ Note M q :=
  QuotientAddGroup.map _ _ (spin M g) (by
    rintro _ ⟨c,hc,rfl⟩
    exact ⟨_,hc.spinD h,step_spin ..⟩)

def forward (f : M ⟶ N) : Note M q →+ Note N q :=
  QuotientAddGroup.map _ _ (ch f) (by
    rintro _ ⟨c,hc,rfl⟩
    exact ⟨_,hc.ch f,step_ch ..⟩)

lemma turn_jot {g : Γ} (h : g ∈ D q) (b : Col M 1) :
    turn h (jot q b) = jot q (spin M g b) := rfl

lemma forward_jot (f : M ⟶ N) : forward f (jot q b) = jot q (ch f b) := rfl

lemma forward_turn (f : M ⟶ N) {g : Γ} (h : g ∈ D q) :
    forward f (turn h x) = turn h (forward f x) := by
  obtain ⟨b,rfl⟩ : ∃ b, jot q b = x := QuotientAddGroup.mk'_surjective _ _
  rw [turn_jot, forward_jot, forward_jot, turn_jot, ch_spin]

/-- A valid margin note for z in Q. -/
def Tracks (x : Note M q) (z : Col M 2) : Prop :=
  ∃ b, Fixed (I q) b ∧ step b = z ∧ jot q b = x

lemma tracks_zero : Tracks (0 : Note M q) 0 := ⟨0,fixed_zero,map_zero _,map_zero _⟩

lemma Tracks.sub (hx : Tracks x z) (hy : Tracks y t) : Tracks (x-y) (z-t) := by
  obtain ⟨a,ha,rfl,rfl⟩ := hx
  obtain ⟨b,hb,rfl,rfl⟩ := hy
  exact ⟨_,ha.sub hb,map_sub ..,map_sub ..⟩

lemma Tracks.map (hx : Tracks x z) (f : M ⟶ N) : Tracks (forward f x) (ch f z) := by
  obtain ⟨a,ha,rfl,rfl⟩ := hx
  exact ⟨_,ha.ch f,step_ch ..,rfl⟩

lemma Tracks.rep (hx : Tracks x z) (h : jot q b = x) :
    Fixed (I q) b ∧ step b = z := by
  obtain ⟨a,ha,rfl,rfl⟩ := hx
  obtain ⟨c,hc,e⟩ := jot_eq.mp h.symm
  rw [show b = a - step c by rw [e]; abel]
  exact ⟨ha.sub hc.step, by rw [map_sub, step_step, sub_zero]⟩

/-- Support condition. -/
def Clean (x : Note M q) : Prop :=
  ∃ b, jot q b = x ∧ ∀ g ∈ inertia q, b ![1,(loc q g)⁻¹] = b ![1,1]

lemma clean_zero : Clean (0 : Note M q) := ⟨0,map_zero _,fun _ _ => rfl⟩

lemma Clean.sub (hx : Clean x) (hy : Clean y) : Clean (x-y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact ⟨_,map_sub _ a b, fun g hg => congrArg₂ (· - ·) (ha g hg) (hb g hg)⟩

lemma Clean.map (hx : Clean x) (f : M ⟶ N) : Clean (forward f x) := by
  obtain ⟨a,rfl,ha⟩ := hx
  exact ⟨ch f a,rfl,fun g hg => congrArg f (ha g hg)⟩

lemma Clean.unique (hx : Clean x) (hy : Clean y) (tx : Tracks x z) (ty : Tracks y z) : x = y := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  obtain ⟨fa,rfl⟩ := tx.rep (b := a) rfl
  obtain ⟨fb,e⟩ := ty.rep (b := b) rfl
  refine (jot_test fa fb e.symm).mpr ⟨0,fun g hg => ?_⟩
  rw [ha g hg, hb g hg, ← step_loop, ← step_loop, e, sub_self, map_zero, sub_self]

lemma inertia_small {P : Γ → Prop} (h : ∀ᶠ g in nhds 1, P g) :
    ∀ᶠ q in cofinite, ∀ g ∈ inertia q, P (loc q g) := by
  have e : ∀ᶠ q in cofinite, (I q : Set Γ) ⊆ {g | P g} := FPlace.eventually_inertia_subset h
  exact e.mono fun q hq _ hg => hq (loc_I q hg)

section
variable [DiscreteTopology M]

lemma clean_eventually (b : Col M 1) : ∀ᶠ q in cofinite, Clean (jot q b) := by
  have c : Continuous (fun g : Γ => b ![1,g⁻¹]) := by fun_prop
  have e : ∀ᶠ g in nhds (1 : Γ), b ![1,g⁻¹] = b ![1,1] := by
    exact (c.tendsto 1).eventually (show ∀ᶠ x in nhds _, x = b ![1,1] by simp [nhds_discrete])
  exact (inertia_small e).mono fun _ h => ⟨_,rfl,h⟩

variable [Finite M]

lemma clean_forces :
    ∀ᶠ q in cofinite, ∀ b : Col M 1, Clean (jot q b) →
      ∀ g ∈ inertia q, b ![1,(loc q g)⁻¹] = b ![1,1] := by
  filter_upwards [inertia_small (eventually_all.mpr fun x : M => CRep.eventually_fixed x)]
    with q h b hb g hg
  obtain ⟨a,e,ha⟩ := hb
  obtain ⟨c,hc,dc⟩ := jot_eq.mp e
  have := (spin_vertex_iff _ (hc.step _ (loc_I q hg))).mp (hc _ (loc_I q hg))
  rw [h g hg, sub_self, dc, ContinuousMap.sub_apply, sub_eq_zero] at this
  have d : step a = step b := by rw [← sub_eq_zero, ← map_sub, ← dc, step_step]
  rw [← this, ha g hg, ← step_loop, d, step_loop]

private abbrev F (q : Primes) := loc q (localFrob ℚ_[q])

private lemma labels (q : Primes) {S : Type} [TopologicalSpace S] [Finite S]
    (t : S) (f : S → S) (hf : Function.Injective f) :
    ∃ l : C(Γ,S), (∀ v g, g ∈ I q → l (v*g) = l v) ∧ (∀ v, f (l (v*F q)) = l v) := by
  obtain ⟨r,hr,_⟩ := sliced q
  let : TopologicalSpace (Equiv.Perm S) := ⊥
  have : DiscreteTopology (Equiv.Perm S) := ⟨rfl⟩
  let e : Equiv.Perm S := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  obtain ⟨L,hL⟩ := ZHat.exists_lift e
  refine ⟨⟨fun v => L ((localDegreeMap ℚ_[q] (r v))⁻¹) t,
    (continuous_of_discreteTopology (f := fun a : Equiv.Perm S => a t)).comp (by fun_prop)⟩, ?_, ?_⟩
  · rintro v _ ⟨g,hg,rfl⟩
    change L ((localDegreeMap _ (r (v * loc q g)))⁻¹) t = _
    have eqn : localDegreeMap ℚ_[q] g = 1 := localDegreeMap_eq_one_iff.mpr hg
    rw [hr, map_mul, eqn, mul_one]; rfl
  · intro v
    change e (L ((localDegreeMap _ (r (v * loc q _)))⁻¹) t) = _
    rw [hr, map_mul, localDegreeMap_frob, mul_inv_rev, map_mul, map_inv, hL,
      ← Equiv.Perm.mul_apply, mul_inv_cancel_left]
    rfl

private lemma antidifference {c : Col M 0} (hc : Fixed (I q) c)
    (dc : step c = spin M (F q) b - b) :
    ∃ u, Fixed (I q) u ∧ spin M (F q) u - c = u := by
  let W := Set.range (fun g => spin M g b)
  have : Finite W := (spin_finite b).to_subtype
  let S := {s : Col M 0 // Fixed (I q) s ∧ b - step s ∈ W}
  have : Finite S := Finite.of_injective
    (fun s => ((⟨b - step s.val,s.property.2⟩ : W),s.val (fun _ => 1))) (by
      intro s t h
      apply Subtype.ext
      exact vertex_ext (sub_right_inj.mp (congrArg Subtype.val (congrArg Prod.fst h))) 1
        (congrArg Prod.snd h))
  let start : S := ⟨0,fixed_zero, 1, by simp [spin_one]⟩
  let f (s : S) : S := ⟨spin M (F q) s.val - c, (s.property.1.spinD (loc_D ..)).sub hc, by
    obtain ⟨g,hg⟩ := s.property.2
    exact ⟨F q * g, by beta_reduce at hg ⊢; rw [spin_mul,hg,map_sub,map_sub,step_spin,dc]; abel⟩⟩
  have fi : Function.Injective f := by
    intro s t h
    have e : spin M (F q) s.val = spin M (F q) t.val :=
      sub_left_inj.mp (congrArg Subtype.val h)
    apply Subtype.ext
    simpa [← spin_mul, spin_one] using congrArg (spin M (F q)⁻¹) e
  obtain ⟨l,li,lf⟩ := labels q start f fi
  refine ⟨⟨fun v => (l (v 0)).val v, ?_⟩, ?_, ?_⟩
  · exact (continuous_subtype_val.comp
      (l.continuous.comp (continuous_apply (0 : Fin 1)))).eval continuous_id
  · intro g hg
    ext v
    change spin M g (l (v 0 * g)).val v = (l (v 0)).val v
    rw [li _ g hg, (l _).property.1 g hg]
  · ext v
    exact DFunLike.congr_fun (congrArg Subtype.val (lf (v 0))) v

omit [Finite M] in
private lemma fixed_D (hi : Fixed (I q) b) (hf : spin M (F q) b = b) :
    Fixed (D q) b := by
  rintro _ ⟨g,rfl⟩
  have := disc_col (M := M) (n := 1)
  exact GalAbs.local_induction (F := ℚ_[q]) (P := fun h => spin M (loc q h) b = b) g
    (fun _ hh => hi _ (loc_I q hh)) hf
    (fun _ _ h₁ h₂ => by rw [map_mul,spin_mul,h₂,h₁])
    (isClosed_eq ((spin_cont b).comp (loc q).continuous) continuous_const)

/-- A decomposition-equivariant note admits a decomposition-invariant representative. -/
lemma Tracks.headline (hx : Tracks x z) (h : ∀ g (hg : g ∈ D q), turn hg x = x) :
    ∃ b, Fixed (D q) b ∧ step b = z ∧ jot q b = x := by
  obtain ⟨b,hb,rfl,rfl⟩ := hx
  have hh := h (F q) (loc_D ..)
  rw [turn_jot] at hh
  obtain ⟨c,hc,dc⟩ := jot_eq.mp hh
  obtain ⟨u,hu,fu⟩ := antidifference hc dc
  refine ⟨b - step u, fixed_D (hb.sub hu.step) ?_,
    by rw [map_sub,step_step,sub_zero], by rw [map_sub,jot_step hu,sub_zero]⟩
  rw [map_sub, ← step_spin, sub_eq_iff_eq_add.mp fu, map_add, dc]
  abel

end

section localData

abbrev Here (M : CRep R Γ) (q : Primes) := (M.res (loc q)).Cochain 1

/-- Passing between an ordinary local primitive c and a decomposition-invariant note x. -/
def Link (z : M.Cochain 2) (c : Here M q) (x : Note M q) : Prop :=
  ∃ b, Fixed (D q) b ∧ step b = homg z ∧ cut (loc q) b = homg c ∧ jot q b = x

variable {u v : M.Cochain 2} {c d : Here M q}

lemma Link.tracks (h : Link u c x) : Tracks x (homg u) := by
  obtain ⟨b,hb,db,_,rfl⟩ := h
  exact ⟨b,hb.le I_le,db,rfl⟩

lemma Link.turn (h : Link u c x) (g : Γ) (hg : g ∈ D q) : turn hg x = x := by
  obtain ⟨b,hb,_,_,rfl⟩ := h
  rw [turn_jot,hb g hg]

lemma Link.diff (h : Link u c x) :
    (M.res (loc q)).d 1 c = CRep.mapCochain (loc q) (𝟙 _) 2 u := by
  obtain ⟨b,_,db,e,_⟩ := h
  apply homg_inj
  rw [← step_homg, ← e, ← cut_step, db, cut_homg]

lemma Tracks.local_cochain [DiscreteTopology M] [Finite M] (hx : Tracks x (homg u))
    (h : ∀ g (hg : g ∈ D q), turn hg x = x) :
    ∃ c, Link u c x := by
  obtain ⟨b,hb,db,rfl⟩ := hx.headline h
  obtain ⟨c,e⟩ := exists_homg (cut (loc q) b) (fun g => by rw [spin_cut,hb _ (loc_D q g)])
  exact ⟨c,b,hb,db,e.symm,rfl⟩

lemma link_exists (hu : M.d 2 u = 0)
    (hc : (M.res (loc q)).d 1 c = CRep.mapCochain (loc q) (𝟙 _) 2 u) :
    ∃ x, Link u c x := by
  obtain ⟨r,hr,hr'⟩ := sliced q
  obtain ⟨b,hb,db,e⟩ := prolong (loc q) (homg u)
    (by rw [step_homg,hu,map_zero]) (fun _ => spin_homg ..)
    (homg c) (by rw [step_homg,hc,cut_homg]) (spin_homg c) r r.continuous hr hr'
  refine ⟨_,b,?_,db,e,rfl⟩
  rintro _ ⟨g,rfl⟩
  exact hb g

lemma Link.sub (hx : Link u c x) (hy : Link v d y) : Link (u-v) (c-d) (x-y) := by
  obtain ⟨a,ha,da,ea,rfl⟩ := hx
  obtain ⟨b,hb,db,eb,rfl⟩ := hy
  exact ⟨_,ha.sub hb,by rw [map_sub,da,db,map_sub],by rw [map_sub,ea,eb,map_sub],map_sub ..⟩

lemma Link.map (hx : Link u c x) (f : M ⟶ N) :
    Link (push f 2 u)
      (CRep.mapCochain (ContinuousMonoidHom.id _) (M := M.res (loc q)) (f.res (loc q)) 1 c)
      (forward f x) := by
  obtain ⟨b,hb,db,e,rfl⟩ := hx
  refine ⟨_,hb.ch f,?_,?_,rfl⟩
  · rw [step_ch,db,push,homg_map]
  · rw [homg_map, ← e]; rfl

lemma edge (e : cut (loc q) b = homg c) (g : GroupAt q) :
    b ![1,(loc q g)⁻¹] = c (fun _ => g) := by
  rw [← cut_edge,e,homg_edge]

lemma Link.unique (hx : Link u c x) (hy : Link u c y) : x = y := by
  obtain ⟨a,ha,da,ea,rfl⟩ := hx
  obtain ⟨b,hb,db,eb,rfl⟩ := hy
  refine (jot_test (ha.le I_le) (hb.le I_le) (da.trans db.symm)).mpr ⟨0,fun g _ => ?_⟩
  rw [edge ea, edge eb, sub_self,map_zero,sub_self]

lemma Link.test (hx : Link u c x) (k : M.Cochain 1) (hk : M.d 1 k = u) :
    jot q (homg k) = x ↔
      ∃ w, ∀ g ∈ inertia q, k (fun _ => loc q g) - c (fun _ => g) = M.ρ (loc q g) w - w := by
  obtain ⟨b,hb,db,e,rfl⟩ := hx
  rw [jot_test (fixed_homg k _) (hb.le I_le) (by rw [step_homg,hk,db])]
  simp only [homg_edge,edge e]

lemma Link.clean (hx : Link u c x)
    (h : ∀ g ∈ inertia q, c (fun _ => g) = c (fun _ => 1)) :
    Clean x := by
  obtain ⟨b,hb,db,e,rfl⟩ := hx
  refine ⟨_,rfl,fun g hg => ?_⟩
  rw [edge e,h g hg, ← edge e 1,map_one,inv_one]

lemma clean_link [DiscreteTopology M] [Finite M] (u : M.Cochain 2) :
    ∀ᶠ q in cofinite, ∀ (c : Here M q) x, Link u c x → Clean x →
      ∀ g ∈ inertia q, c (fun _ => g) = c (fun _ => 1) := by
  filter_upwards [clean_forces (M := M)] with q h c x hx cx g hg
  obtain ⟨b,hb,db,e,rfl⟩ := hx
  rw [← edge e, ← edge e 1,map_one,inv_one]
  exact h b cx g hg

lemma visits_test {k : M.Cochain 1} (hk : M.d 1 k = 0) :
    jot q (homg k) = 0 ↔
      ∃ w, ∀ g ∈ inertia q, k (fun _ => loc q g) = M.ρ (loc q g) w - w := by
  have h : Link (0 : M.Cochain 2) (0 : Here M q) 0 :=
    ⟨0,fixed_zero,by simp,by simp,map_zero _⟩
  simpa using h.test k hk

end localData

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
