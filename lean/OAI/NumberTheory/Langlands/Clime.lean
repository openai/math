module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Coin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Levy
public import OAI.NumberTheory.Langlands.TelemetryPalette

/-!
# Pulling wages onto a common floor
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ArithmeticShtukas Mountain Mizzle MGL Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]

lemma outlook_light (S : FieldSetup F) (A) (V) :
    (S.outlook A V).light = Space.focus S A :=
  Set.ext fun _ => (Space.mem_focus _ _).symm

variable {S : FieldSetup F} {p : Nat.Primes} {A : Set (AutoSpace S.n F)}

namespace Space

lemma booked_wash {w : S.Space} {s} (hw : w ∈ focus S A) (hs : s ∈ 𝓝 1) :
    (climate S).Booked w (focus S (wash S A s)) :=
  (climate S).booking (isClosed_focus ..) ((focus S (wash S A s)).restrictScalars ℝ).convex
    (mem_of_superset hs (fun _ hu => smul_mem_focus hw hu))

end Space

lemma packedSpace (S : FieldSetup F) : PackedSpace S := by
  intro w
  rw [Metric.mem_closure_iff]
  intro ε hp
  obtain ⟨A,ha,v,hv,d,_⟩ := w.approx (half_pos hp)
  exact ⟨v,⟨A,ha,(Space.mem_focus _ _).mp hv⟩,d.trans_lt (half_lt_self hp)⟩

namespace Scope

variable (l : S.Scope p) [HaveLocale]

lemma spaceRead_bank (w : S.Space) : l.Bank (l.read w) :=
  (l.mem_weightsUnram _).mp (l.read_unram w)

lemma spaceRead_avg {Ω : Puddle S} {w v : S.Space} (h : Mean Ω (fun u => u • w) v) :
    l.Avg Ω (l.read w) (l.read v) := by
  refine ⟨l.spaceRead_bank w,l.spaceRead_bank v,_,(l.read.continuous.comp
    ((Space.climate S).continuous w)).continuousOn,
    fun _ _ => l.spaceRead_bank _, fun _ _ _ => l.read_smul_val ..,?_⟩
  exact h.send (l.read.restrictScalars ℝ).toLinearMap (convex_univ ..)
    (fun _ _ => trivial) l.read.continuous.continuousAt.continuousWithinAt

end Scope

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Sweep Emission Stereo MGL Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} [HaveLocale]
    {A : Set (AutoSpace S.n F)} {V : Set (Offset S.n F)} {c : ℝ}

section Small

variable {X Y : Dial} {u : Parcel (Worth.Mask S) X Y}
    {x : l.Weight → X.C.Obj → ℂ} {y : l.Weight → Y.C.Obj → ℂ}

lemma CargoLot.outlook (h : CargoLot u (l.summer A V) c x y) :
    CargoLot u (S.outlook A V) c (x ∘ l.read) (y ∘ l.read) := by
  refine h.via (t' := S.outlook A V) l.read.toLinearMap ?_
    rfl le_rfl (fun _ m => m) ?_ ?_ ?_
  · exact fun _ _ => l.norm_read _
  · exact fun _ _ => l.spaceRead_bank _
  · exact fun _ _ _ _ _ h' => l.spaceRead_avg h'
  · exact fun _ _ m => m

lemma coin_of (w : S.Space) {b : X.C.Obj → ℂ} {d : Y.C.Obj → ℂ}
    (ex : b = x (l.read w)) (ey : d = y (l.read w))
    (h : ∀ A : Set (AutoSpace S.n F), IsCompact A →
      ∃ V ∈ 𝓝 (1 : Offset S.n F), ∃ c, CargoLot u (l.summer A V) c x y) :
    Coin S u b d := by
  refine ⟨w,x ∘ l.read,y ∘ l.read,ex,ey,fun A a => ?_⟩
  obtain ⟨_,v,_,t⟩ := h A a
  exact ⟨_,v,_,t.outlook⟩

end Small

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {T : Theme I}
    [Serre.Available.{0}] [MintLaw]
    {t : Twin} {o : Thermo t} {b : Crew K T} {m : T.Records}
    {g : Bids (Worth.Mask S) b U m} {x : Award b U m t.fx l.Weight}
    {y : Award b U m t.fy l.Weight}

lemma Merchant.outlook (h : Merchant o b U m g (l.summer A V) c x y) :
    Merchant o b U m g (S.outlook A V) c
      (x.via l.read.toLinearMap) (y.via l.read.toLinearMap) := by
  refine h.via (a' := S.outlook A V) l.read.toLinearMap ?_
    rfl le_rfl (fun _ m => m) ?_ ?_ ?_
  · exact fun _ _ => l.norm_read _
  · exact fun _ _ => l.spaceRead_bank _
  · exact fun _ _ _ _ _ h' => l.spaceRead_avg h'
  · exact fun _ _ m => m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
