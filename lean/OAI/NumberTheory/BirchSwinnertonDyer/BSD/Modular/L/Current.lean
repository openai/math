module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.ModQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors

/-!
# Currents

Actions of the deck group and its finite-field slots on fixed level
vectors; assembly of oars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Auto Module
open Nat (Primes)
open Auto.LocalLevel (ball)

variable {q : Primes}
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] [DistribMulAction G V]

/-- A finite group slot acts on S. -/
structure Current (q : Primes) (S : Submodule R V) : Prop where
  fixed (x : S) : FixedAt q (ball q 1) (x : V)
  flow (x : S) (g) : hereF q g • (x : V) ∈ S

variable [SMulCommClass G R V]

namespace Current
variable {S : Submodule R V}

def flowAct (h : Current q S) : GL2 (ZMod q) →* End R S where
  toFun g :=
    { toFun := fun x => ⟨hereF q g • (x : V), h.flow x g⟩
      map_add' := fun _ _ => Subtype.ext (smul_add ..)
      map_smul' := fun _ _ => Subtype.ext (smul_comm ..) }
  map_one' := LinearMap.ext fun x => Subtype.ext (h.fixed x).hereF_one
  map_mul' := fun _ _ => LinearMap.ext fun x => Subtype.ext ((h.fixed x).hereF_mul ..)

lemma flow_apply (h : Current q S) (g) (x) : (h.flowAct g x : V) = hereF q g • (x : V) := rfl

lemma commute {r : Primes} (h : Current q S) (h' : Current r S) (hne : q ≠ r)
    (g g') : Commute (h.flowAct g) (h'.flowAct g') := by
  have c : Commute (hereF q g) (hereF r g') := here_commute (by simp [hereF,hne])
  exact LinearMap.ext fun _ => Subtype.ext (by
    rw [End.mul_apply,End.mul_apply,flow_apply,flow_apply,flow_apply,flow_apply,
      ← mul_smul,← mul_smul,c.eq])

lemma iw (h : Current q S) {x} (hx : Bfix h.flowAct x) :
    FixedAt q (Auto.iw q) (x : V) :=
  fixedAt_iw_iff_hereF.mpr ⟨h.fixed _,fun _ hg => congrArg Subtype.val (hx _ hg)⟩

lemma proIw (h : Current q S) {x} (hx : Ufix h.flowAct x) :
    FixedAt q (Auto.proIw q) (x : V) :=
  fixedAt_proIw_iff.mpr ⟨h.fixed _,fun _ => congrArg Subtype.val (hx _)⟩

lemma spherical (h : Current q S) {x} (hx : ∀ g, h.flowAct g x = x) :
    FixedAt q ⊤ (x : V) :=
  fixedAt_top_iff_hereF.mpr ⟨h.fixed _,fun _ => congrArg Subtype.val (hx _)⟩

lemma super (h : Current q S) {x} (hx : ∀ g, chant h.flowAct (h.flowAct g x) = 0) :
    Super q (x : V) := by
  refine ⟨h.fixed _,fun g => ?_⟩
  simpa [chant,LinearMap.sum_apply,flow_apply,usum_apply] using congrArg Subtype.val (hx g)

end Current

def sleepers (q : Primes) : Set (GL2 (ZMod q)) :=
  {g | ∃ a i, a⁻¹ * GL2.upper i * a = g}

/-- Slot condition of acting flat. -/
def lull (q : Primes) : LocalLevel q := .preimage q (Subgroup.closure (sleepers q))

lemma ball_le_lull : ball q 1 ≤ lull q :=
  LocalLevel.ball_one_le_preimage _

lemma Current.lull_iff {S : Submodule R V} (h : Current q S) (x : S) :
    FixedAt q (lull q) (x : V) ↔ ∀ g, Ufix h.flowAct (h.flowAct g x) := by
  rw [lull,fixedAt_preimage_iff, and_iff_right (h.fixed _)]
  constructor
  · intro e g i
    have hm : g⁻¹ * GL2.upper i * g ∈ Subgroup.closure (sleepers q) :=
      Subgroup.subset_closure ⟨g,i,rfl⟩
    have eq := congrArg (h.flowAct g) (show h.flowAct _ x = x from Subtype.ext (e _ hm))
    rwa [← End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left,map_mul] at eq
  · intro e g hg
    suffices h.flowAct g x = x from congrArg Subtype.val this
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨a,i,rfl⟩ := hg
      rw [mul_assoc,map_mul,End.mul_apply,map_mul,End.mul_apply,e,
        ← End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
    | one => simp
    | mul a b _ _ ha hb => rw [map_mul,End.mul_apply,hb,ha]
    | inv a _ ha =>
      have e := congrArg (h.flowAct a⁻¹) ha.symm
      rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one] at e

def spindrift (q : Primes) (g : GL2 (ZMod q)) (x : V) : V :=
  stamp (fun a => hereF q (a*g) • x)

/-- Ambient version of Peak. -/
def Sea (q : Primes) (f : GL2 (ZMod q) → R) (x : V) : Prop :=
  ∀ g, spindrift q g x = f g • x

variable {W : Type} [AddCommGroup W] [Module R W] [DistribMulAction G W]

omit [SMulCommClass G R V] in
lemma spindrift_map (e : V →ₗ[R] W) (he : ∀ g x, e (g • x) = (g : G) • e x)
    (g) (x) : e (spindrift q g x) = spindrift q g (e x) := by
  rw [spindrift,spindrift,stamp_map]; simp only [he]

omit [SMulCommClass G R V] in
lemma Sea.map (e : V →ₗ[R] W) (he : ∀ g x, e (g • x) = (g : G) • e x)
    {f : GL2 (ZMod q) → R} {x} (h : Sea q f x) : Sea q f (e x) := by
  intro g
  rw [← spindrift_map e he,h,map_smul]

lemma Current.sea {S : Submodule R V} (h : Current q S) (x : S) (f : GL2 (ZMod q) → R) :
    Sea q f (x : V) ↔ Peak h.flowAct f x := by
  refine forall_congr' fun g => ?_
  rw [← S.subtype_injective.eq_iff,stamp_apply,stamp_map]
  simp only [← End.mul_apply, ← map_mul]
  rfl

/-! ## Deck action -/

structure Hull (K : Level) : Prop where
  center : K.Centered
  le : K ≤ neat
  normal : neat.sub ≤ Subgroup.normalizer K.sub

structure Pier (K : Level) (q : Primes) : Prop where
  marker : q ≠ prime3
  level : K q = (ball q 1).center

abbrev Wheel := neat.sub

def keel (K : Level) : Subgroup Wheel := K.sub.subgroupOf neat.sub

variable {K : Level}

lemma Hull.n : (h : Hull K) → (keel K).Normal := by
  intro h
  exact Subgroup.normal_subgroupOf_of_le_normalizer h.normal

def detach (q : Primes) : Wheel →* Wheel :=
  ((G.away q).comp neat.sub.subtype).codRestrict _ (fun g => Level.cut_mem g.prop _)

lemma keel_detach (q : Primes) (g) (hg : g ∈ keel K) : detach q g ∈ keel K :=
  Level.cut_mem hg _

def pierHere (h : q ≠ prime3) (g : GL2 (ZMod q)) : Wheel :=
  ⟨hereF q g, by simp [hereF,h]⟩

lemma detach_here (h : q ≠ prime3) (g) : detach q (pierHere h g) = 1 := by
  apply Subtype.ext
  change G.away q (hereF q g) = 1
  ext r : 1
  by_cases e : r = q
  · subst r; simp
  · simp [hereF,e]

variable (q)
lemma coord_exists (d : Wheel) : ∃ k, includeK q k = d.val q := by
  obtain ⟨k,-,e⟩ := d.prop q
  exact ⟨k,e⟩

def coord : Wheel →* GL2 ℤ_[q] where
  toFun d := (coord_exists q d).choose
  map_one' := includeK_injective (by rw [(coord_exists _ _).choose_spec,map_one]; rfl)
  map_mul' := fun a b => includeK_injective (by rw [(coord_exists _ _).choose_spec,map_mul,
    (coord_exists _ _).choose_spec,(coord_exists _ _).choose_spec]; rfl)

lemma coord_spec (d) : includeK q (coord q d) = d.val q := (coord_exists q d).choose_spec

def glass : Wheel →* GL2 (ZMod q) := (reduceK q).comp (coord q)

variable {q}

lemma glass_here (h : q ≠ prime3) (g) : glass q (pierHere h g) = g := by
  have e : coord q (pierHere h g) = liftK q g := includeK_injective (by simp [coord_spec,pierHere,hereF])
  simp [glass,e]

lemma glass_cross {r : Primes} (hne : q ≠ r) (h : r ≠ prime3) (g) :
    glass q (pierHere h g) = 1 := by
  have e : coord q (pierHere h g) = 1 :=
    includeK_injective (by simp [coord_spec,pierHere,hereF,hne])
  simp [glass,e]

lemma Pier.scalar (h : Pier K q) (d) (hd : d ∈ keel K) : ∃ b, glass q d = GL2.scalar b := by
  obtain ⟨k,hk,e⟩ := hd q
  obtain rfl : k = coord q d := includeK_injective (by rw [coord_spec,e]; rfl)
  rw [h.level] at hk
  exact (LocalLevel.mem_ball_one_center _).mp hk

namespace Hull

variable (h : Hull K)

def turn (h : Hull K) : Wheel →* End R (fixedSpace V R K) where
  toFun d := {
    toFun := fun x => ⟨d.val • x.val, Fixed.translate x.prop (h.normal d.prop)⟩
    map_add' := fun _ _ => Subtype.ext (smul_add ..)
    map_smul' := fun _ _ => Subtype.ext (smul_comm ..) }
  map_one' := LinearMap.ext fun _ => Subtype.ext (one_smul ..)
  map_mul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (mul_smul ..)

lemma low (d) (hd : d ∈ keel K) : h.turn (R := R) (V := V) d = 1 :=
  LinearMap.ext fun x => Subtype.ext (x.prop _ hd)

include h

lemma current (hq : Pier K q) : Current q (fixedSpace V R K) where
  fixed x := (Fixed.fixedAt x.prop hq.level).mono (ball q 1).le_center
  flow x g := Fixed.translate x.prop (h.normal (pierHere hq.marker g).prop)

lemma turn_here (hq : Pier K q) (g) :
    h.turn (V:=V) (R:=R) (pierHere hq.marker g) = (h.current hq).flowAct g := rfl

lemma factor (hq : Pier K q) (d) :
    h.turn (V:=V) (R:=R) d = (h.current hq).flowAct (glass q d) * h.turn (detach q d) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [End.mul_apply,Current.flow_apply,glass,MonoidHom.comp_apply,((h.current hq).fixed _).hereF_reduce]
  change d.val • _ = here q _ • G.away q d.val • x.val
  rw [coord_spec,← mul_smul,G.here_mul_away]

lemma comm (hq : Pier K q) (g d) :
    Commute ((h.current hq).flowAct g) (h.turn (V:=V) (R:=R) (detach q d)) := by
  have c : Commute (hereF q g) (G.away q d.val) := here_commute (by simp)
  rw [← h.turn_here hq]
  exact (show Commute (pierHere hq.marker g) (detach q d) from Subtype.ext c).map _

lemma split (hq : Pier K q) (hs : Sail (h.turn (V:=V) (R:=R)) (keel K))
    (hinj : Function.Injective (fun v : V => q.val • v))
    (quiet : ∀ x : V, FixedAt q (lull q) x → x = 0)
    {f : GL2 (ZMod q) → R} (hf : Song f) :
    ∃ e : End R (fixedSpace V R K), (∀ x, Peak (h.current hq).flowAct f (e x)) ∧
      (∀ x, Peak (h.current hq).flowAct f x → e x = x) ∧
      ∀ r (hr : Pier K r), r ≠ q → ∀ g, Commute ((h.current hr).flowAct g) e := by
  let o : Oar (h.turn (V:=V) (R:=R)) (keel K) (h.current hq).flowAct := {
    proj := glass q
    off := h.turn.comp (detach q)
    factor := h.factor hq
    comm := h.comm hq
    center := hq.scalar
    low := fun d hd => h.low _ (keel_detach q d hd)
    section' := fun g => ⟨_,glass_here hq.marker g, by rw [MonoidHom.comp_apply,detach_here,map_one]⟩
    detect := fun x hx => Subtype.ext (quiet _ (((h.current hq).lull_iff _).mpr
      (stamp_detect_fix _ (fun _ _ hv => Subtype.ext (hinj (congrArg Subtype.val hv))) x hx))) }
  obtain ⟨e,he,he',hc⟩ := o.split hs hf
  refine ⟨e,he,he',fun r hr hne g => ?_⟩
  rw [← h.turn_here hr]
  exact hc _ (glass_cross hne.symm hr.marker g)

end Hull

section

variable {Q : Set Primes}

def reef (h : Hull K) (hp : ∀ q : Q, Pier K q)
    (f : (q : Q) → GL2 (ZMod q.val) → R) : AddSubgroup V :=
  (Submodule.map (fixedSpace V R K).subtype (⨅ q,
    peakSpace (h.current (hp q)).flowAct (f q))).toAddSubgroup

variable {h : Hull K} {hp : ∀ q : Q, Pier K q}
    {f : (q : Q) → GL2 (ZMod q.val) → R}

lemma reef_iff {x : V} :
    x ∈ reef h hp f ↔ Fixed K x ∧ ∀ q, Sea q.val (f q) x := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.prop, fun q => ((h.current (hp q)).sea ..).mpr (Submodule.mem_iInf _ |>.mp hx q)⟩
  · rintro ⟨hx,e⟩
    exact ⟨⟨x,hx⟩,(Submodule.mem_iInf _).mpr (fun q => ((h.current (hp q)).sea ..).mp (e q)),rfl⟩

lemma reef_map (e : End R V) (he : ∀ g x, e (g • x) = (g : G) • e x) :
    ∀ x ∈ reef h hp f, e x ∈ reef h hp f := by
  simp only [reef_iff]
  rintro x ⟨hx,hq⟩
  exact ⟨fun g hg => by rw [← he,hx _ hg],fun q => (hq q).map e he⟩

lemma reef_div [Finite Q] (hs : Sail (h.turn (V:=V) (R:=R)) (keel K))
    (hinj : ∀ q : Q, Function.Injective (fun v : V => q.val.val • v))
    (quiet : ∀ q : Q, ∀ x : V, FixedAt q.val (lull q.val) x → x = 0)
    (hf : ∀ q, Song (f q)) (n : ℕ)
    (hd : ∀ x : V, Fixed K x → ∃ y, Fixed K y ∧ n • y = x) :
    ∀ x ∈ reef (V:=V) h hp f, ∃ y ∈ reef h hp f, n • y = x := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,e⟩ := hd x x.prop
  obtain ⟨z,ez,hz⟩ := divide_peaks (x:=x) (f:=f) (ρ:=fun q => (h.current (hp q)).flowAct)
    (fun q => by
      obtain ⟨e,a,b,c⟩ := h.split (hp q) hs (hinj q) (quiet q) (hf q)
      exact ⟨e,a,b,fun r hne => c _ (hp r) (fun he => hne (Subtype.ext he))⟩)
    ((Submodule.mem_iInf _).mp hx) n ⟨⟨y,hy⟩,Subtype.ext e⟩
  exact ⟨_,⟨z,(Submodule.mem_iInf _).mpr hz,rfl⟩,congrArg Subtype.val ez⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
