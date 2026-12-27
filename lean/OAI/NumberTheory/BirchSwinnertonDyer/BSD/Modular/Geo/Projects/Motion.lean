module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.SpotKum

/-!
# Semilinear motion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

/-- Combined semilinear operator and ambient transport. -/
structure Motion (_p : Projects s) (q : Nat.Primes) where
  σ : Gq q
  op : L ≃+* L
  lift : Move q
  above : Above σ op
  fix : op s = s
  sweeps : Sweeps σ lift

namespace Motion

variable (M : p.Motion q)

def rev : p.Motion q :=
  ⟨_,_,_,M.above.symm,M.op.symm_apply_eq.mpr M.fix.symm,M.sweeps.symm⟩

def trivial (p : Projects s) (q : Nat.Primes) : p.Motion q :=
  ⟨1,1,1,(above_one q).mpr (fun _ => rfl),rfl,Sweeps.one_iff.mpr Fixes.one⟩

variable {P Q : p.Point i}

lemma lift_arch : Above M.σ M.lift := M.sweeps.runs.above

lemma turn_iff : j.turn M.σ = i ↔ i.turn M.σ⁻¹ = j := by
  constructor <;> rintro rfl <;> simp [← Spot.turn_mul,Spot.turn_one]

lemma rev_turn (e : j.turn M.σ = i) : i.turn M.rev.σ = j :=
  M.turn_iff.mp e

def back (e : j.turn M.σ = i) (P : p.Point i) : p.Point j where
  hom := {
    (M.lift.symm.toRingHom.comp P.hom.toRingHom).comp M.op.toRingHom with
    commutes' c := by
      change M.lift.symm (P (M.op _)) = _
      rw [RingEquiv.symm_apply_eq,M.above,P.arch,M.lift_arch]
  }
  value := by
    change M.lift.symm (P (M.op _)) = _
    rw [RingEquiv.symm_apply_eq,M.fix,P.at_s,j.runs_edge M.sweeps.runs,e]

variable (e : j.turn M.σ = i)

lemma back_apply (P) (a) : M.back e P a = M.lift.symm (P (M.op a)) := rfl

lemma back_lift (P) (a) : M.lift (M.back e P a) = P (M.op a) :=
  M.lift.apply_symm_apply _

lemma rev_back (P) : M.rev.back (M.rev_turn e) (M.back e P) = P :=
  Point.ext fun a => (M.back_lift _ _ _).trans (congrArg P (M.op.apply_symm_apply a))

lemma back_rev (Q) : M.back e (M.rev.back (M.rev_turn e) Q) = Q :=
  M.rev.rev_back (M.rev_turn e) Q

def equiv : p.Point i ≃ p.Point j :=
  ⟨M.back e,_,M.rev_back e,M.back_rev e⟩

lemma vert_back (P) (a) : (M.back e P).vert a = P.vert (M.op a) :=
  (Captured.pt _).normG M.sweeps.firmG.symm.steady

/-- Conjugation by inverse lift. -/
def push (h : Move q) : Move q := M.lift⁻¹ * h * M.lift

lemma square (h) (x) : M.lift (M.push h x) = h (M.lift x) :=
  M.lift.apply_symm_apply _

lemma push_fixes (firm : Firm K M.lift) (hh : Fixes K h) : Fixes K (M.push h) :=
  hh.conjugate firm.to

lemma push_carries {k l : Spot q} {T : p.Point k}
    (d : l.turn M.σ = k) (c : Carries h P T) :
    Carries (M.push h) (M.back e P) (M.back d T) :=
  fun a => M.lift.injective (by rw [M.square,M.back_lift,c,M.back_lift])

lemma link (firm : Firm K M.lift) (l : Link K P Q) :
    Link K (M.back e P) (M.back e Q) :=
  let ⟨_,h,c⟩ := l
  ⟨_,M.push_fixes firm h,M.push_carries e e c⟩

lemma link_iff (firm : Firm K M.lift) :
    Link K (M.back e P) (M.back e Q) ↔ Link K P Q :=
  ⟨fun l => by
    simpa only [rev_back] using M.rev.link (M.rev_turn e) firm.symm l,
   M.link e firm⟩

lemma branch : Branch (M.back e P) (M.back e Q) ↔ Branch P Q :=
  M.link_iff e M.sweeps.firm

lemma cluster : Cluster (M.back e P) (M.back e Q) ↔ Cluster P Q :=
  M.link_iff e M.sweeps.runs.firmE

end Motion

lemma Carries.maps {P : p.Point i} {Q : p.Point j}
    (c : Carries h P Q) : Set.MapsTo h (F q : Set _) (F q) :=
  fun _ hx => line.maps h.toRingHom (fun a => (c.arch a).symm ▸ archF q _)
    (c.edge.symm ▸ j.edge_mem) (i.edge_line.symm ▸ hx)

lemma Carries.firm {P : p.Point i} {Q : p.Point j}
    (c : Carries h P Q) (hh : Steady (G q) h) :
    Firm (G q) h :=
  hh.closure_firm ⟨hh.mono FG,fun {x} =>
    ⟨fun hx => h.symm_apply_apply x ▸ c.symm.maps hx, fun hx => c.maps hx⟩⟩

namespace Point

def branchSize (P : p.Point i) : ℕ := {Q | Branch P Q}.ncard

lemma branchSize_eq {P Q : p.Point i} (b : Branch P Q) :
    P.branchSize = Q.branchSize :=
  congrArg Set.ncard (Set.ext fun _ => ⟨b.symm.trans,b.trans⟩)

end Point

namespace Motion

variable (M : p.Motion q) (e : j.turn M.σ = i)

lemma size (P : p.Point i) : (M.back e P).branchSize = P.branchSize :=
  Nat.card_congr ((M.equiv e).subtypeEquiv (fun _ => (M.branch e).symm)).symm

/-- Orientation given asymmetry. -/
lemma lock (ei : i.turn M.σ = i) (P : p.Point i)
    (same : Cluster P (M.back ei P))
    (asym : ∀ Q, Cluster P Q → Q.branchSize = P.branchSize → Branch P Q) :
    Branch P (M.back ei P) :=
  asym _ same (M.size ei P)

variable (i)

lemma inertiaEdge (hi : M.σ ∈ Iq q) : i.turn M.σ = i := i.turn_I hi

abbrev backI (hi : M.σ ∈ Iq q) := M.back (M.inertiaEdge i hi)

end Motion

/-- At most two branches per cluster. -/
def Two (p : Projects s) (q : Nat.Primes) : Prop :=
  ∀ i : Spot q, ∀ P Q R : p.Point i, Cluster P Q → Cluster P R →
    Branch P Q ∨ Branch P R ∨ Branch Q R

/-- Outer vertices see all edges. -/
def Guard (p : Projects s) (outer : Widget q L → Prop) : Prop :=
  ∀ i : Spot q, ∀ P Q : p.Point i, Cluster P Q → ¬ Branch P Q →
    outer P.vert ∨ outer Q.vert

/-- Branch agreement for operators with same residue action. -/
def Flex (p : Projects s) (q : Nat.Primes) : Prop :=
  ∀ (M N : p.Motion q) (hm : M.σ ∈ Iq q) (hn : N.σ ∈ Iq q)
    (i : Spot q) (P : p.Point i),
    P.vert.Prox M.op N.op → Branch (M.backI i hm P) (N.backI i hn P)

lemma Two.other {P P' Q Q' : p.Point i} (two : p.Two q)
    (c : Cluster P Q) (d : Cluster P' Q')
    (n : ¬ Branch P Q) (n' : ¬ Branch P' Q')
    (b : Branch P P') : Branch Q Q' :=
  ((two i P Q Q' c (b.cluster.trans d)).resolve_left n).resolve_left
    (fun h => n' (b.symm.trans h))

/-- Each two-branch cluster fixed with orientation. -/
def Motion.Locks (M : p.Motion q) : Prop :=
  ∀ i : Spot q, ∀ P Q : p.Point i, Cluster P Q → ¬ Branch P Q →
    ∃ e : i.turn M.σ = i, Branch P (M.back e P)

end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
