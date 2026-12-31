module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Harbor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Flows
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Siphon

/-!
# Paid well: patch readings from tap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

/-!
## Ordinary entry on an affixed album
-/

section

open Studio Local CMP

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal} {A : Affix S.F B}
  (g : A.Billed)

@[instance_reducible]
def ordinary (M : Coef) (X : Test) {k} (e : A.cut X = k) :
    Harbor (S.F M) k X.face X.root (B.curve M X) (A.stamp M X) :=
  ⟨_,_,g.place_on M X e⟩

variable {M N : Coef} {X Y : Test} {k j : Set (Paint K)}

lemma map_link (e : A.cut X = k) (f : M →+ N) :
    (ordinary g M X e).Link (ordinary g N X e) (A.map f X) (B.map f X) :=
  ⟨g.map_sync f X, g.bound_map e f⟩

lemma plain_link (M) (e : A.cut X = k) (e' : A.cut Y = j) (q : X ≤ Y) :
    (ordinary g M Y e').Link (ordinary g M X e) (A.plain M q) (B.plain M q) :=
  ⟨g.plain_sync M q, g.bound_plain M e' e q⟩

lemma shift_link (e : A.cut X = k) (e' : A.cut Y = j)
    {a : Dye M} (ha : a.Action) (q : X ≤ Y) :
    (ordinary g M Y e').Link (ordinary g M X e) (A.shift a q) (B.switch a q) :=
  ⟨g.shift_sync ha q,g.bound_shift e' e ha q⟩

end

/-!
## Paid well: patch readings from tap
-/

section

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Spools R (Paint K)} {s : Shader p I}
  {T : Staff (S.warp p) I} {O : Coat s T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
open CMP
variable {B : Album S.nominal} {A : Affix S.F B} {g : A.Billed}

lemma Base.cut {X x k} (h : Base X x k) (A : Affix S.F B) : A.cut X.test = k :=
  (A.uncolored X).trans h.2

lemma Base.mem {X x} {k : Set (Paint K)} (h : Base X x k) : x ∈ X.face :=
  h.1 ▸ X.rooted

variable {X : Fan} {x : ℕ} {k : Set (Paint K)}

variable (O g) in
structure Well (h : Base X x k) (a c : ℝ) (m : ℕ) where
  site : Harbor ((T.patch x a c).F m) k X.test.face X.test.root
    (B.curve (digits p m I) X.test) (A.stamp _ _)
  change : (ordinary g (digits p m I) X.test (h.cut A)).Change site (rat p).toPlace
  emb d z : (site.port.emb d).f z =
    ((A.place (digits p m I) X.test (h.cut A)).emb (d + O.due x a c m)).f
      (((tap O x a c m k).map le_rfl).f z)

variable (O g) in
structure Wells where
  well {X : Fan} {x : ℕ} {k : Set (Paint K)} (h : Base X x k) (a c m) : Well O g h a c m

variable (O) (h : Base X x k) (a c : ℝ) (m : ℕ)

/-- Port amenities of the patch slot. -/
structure Inland (F : Fabric R (Paint K)) (k : Set (Paint K)) (l : Finset ℕ) (i : ℕ) :
    Prop where
  dry : Dry F k l
  amenities {Z : DC R} (r : Port F k Z l i) : r.raft.OK ∧ r.Joined

lemma due_single :
    O.due x a c m = drip K x (Finsupp.single (rat p).toPlace (O.cost a c m * (tuner p).gain)) :=
  (lined K x (u := tuner p) rfl 0).scale _

include h in
lemma Base.due_pegs : Pegs K X.face (O.due x a c m) := by
  rw [due_single]
  exact Pegs.drip h.mem _

variable {O} (crew : O.Crew ρ D)
include crew

variable (g) in
lemma has_well (land : Inland ((T.patch x a c).F m) k X.face x) :
    Nonempty (Well O g h a c m) := by
  obtain ⟨rfl,_⟩ := show Base X x k from h
  have r : Port.Refit X.face
      (fun _ => (tap O X.root a c m k).map le_rfl)
      (fun _ => (refill O X.root a c m k).map le_rfl) := {
    dry := land.dry
    fee := h.due_pegs O a c m
    nonneg := crew.due_nn ..
    left := by
      intro d z
      rw [← LinearMap.comp_apply, ← DC.Hom.comp_f, ← Op.comp_map,
        refill_tap _ _ _ _ _ crew, Op.pay_map, Op.id_map]
    right := by
      intro d z
      rw [← LinearMap.comp_apply, ← DC.Hom.comp_f, ← Op.comp_map,
        tap_refill _ _ _ _ _ crew, Op.pay_map, Op.id_map]
    comm i z := by rw [Op.pre_apply,Op.post_apply] }
  let t := ordinary g (digits p m I) X.test (h.cut A)
  obtain ⟨ok,j⟩ := land.amenities (t.port.refit r)
  obtain ⟨site,ch,emb⟩ := Harbor.Change.adjust (h:=t) (g.place_joined _ _ _)
    (due_single O a c m) r ok j
  exact ⟨⟨site,ch,emb⟩⟩

end

/-!
## River from wells
-/

section

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Spools R (Paint K)} {s : Shader p I}
  {T : Staff (S.warp p) I} {O : Coat s T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
open CMP
variable {B : Album S.nominal} {A : Affix S.F B} {g : A.Billed}

lemma Base.line {X x} {k : Set (Paint K)} (h : Base X x k) (d : Holes)
    {u : Tuner} {v} (hv : u.v = v) :
    Port.Lined X.test.root v (-drip K x d) (d v) (u.trig K x) u.gain := by
  rw [← h.1]
  exact lined K _ hv d

lemma Base.peg {X x} {k : Set (Paint K)} (h : Base X x k) (d) :
    Pegs K X.face (-drip K x d) := (Pegs.drip h.mem d).neg

namespace Wells

variable (W : Wells O g)

open Classical in
def river : River p B T where
  ins X x k a c d v u m :=
    if h : Base X x k then
      (W.well h a c m).site.enter v (-drip K x d) (d v) (u.trig K x) u.gain
    else 0

lemma ins {X x k} (h : Base X x k) (a c d v u m) :
    W.river.ins X x k a c d v u m =
      (W.well h a c m).site.enter v (-drip K x d) (d v) (u.trig K x) u.gain := by
  simp [river,h]

end Wells

lemma relay {X x k} {h : Base X x k} {Y y j} {h' : Base Y y j} {a c m a' c' n}
    (u : Well O g h a c m) (v : Well O g h' a' c' n)
    {α f} (l : (ordinary g (digits p m I) X.test (h.cut A)).Link
      (ordinary g (digits p n I) Y.test (h'.cut A)) α f) :
    u.site.Link v.site α f :=
  (u.change.rev.trans l).trans v.change.fwd

end

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
