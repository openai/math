module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.JobsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Absorb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Coherence
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Gather
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch

/-!
# Auditing panels

Replacing slack by responses per leaf, which can then be summed out
against a desk.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open CategoryTheory.Langlands

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H} {d : Pole}
variable {K L S T M : Label I} {A B : I → C}

/-- Begin by combining pointwise on the audit label. -/
abbrev Probe.vs (x : Probe H d K A) (p : Offer C H (T ×ₗ K)) :=
  (x.pull fun _ => Prod.snd).prepend p

abbrev Probe.against (x : Probe H d K A) (p : Offer C H (T ×ₗ K)) :=
  (x.vs p).sum

abbrev at₁ (x : Probe H d K A) (L : Label I) :=
  x.pull (K := K ×ₗ L) fun _ => Prod.fst

abbrev at₂ (K : Label I) (x : Probe H d L A) :=
  x.pull (K := K ×ₗ L) fun _ => Prod.snd

abbrev key₁ (T K L : Label I) : (T ×ₗ K ×ₗ L).Arr (T ×ₗ K) :=
  fun _ l => (l.1,l.2.1)

abbrev key₂ (T K L : Label I) : (T ×ₗ K ×ₗ L).Arr (T ×ₗ L) :=
  fun _ l => (l.1,l.2.2)

abbrev auditPair (p : Offer C H (T ×ₗ K)) (q : Offer C H (T ×ₗ L)) :=
  (p.pull (key₁ T K L)).pair (q.pull (key₂ T K L))

lemma audit_split (R S' : Audit (H × ℝ) S)
    {o : Offer C H (T ×ₗ (R.pair S').K)} (h : ((R.pair S').desk.play w).permits o) :
    ∃ p q, (R.desk.play w).permits p ∧ (S'.desk.play w).permits q ∧ o = auditPair p q := by
  rw [Player.audit_desk] at h
  obtain ⟨_,_,⟨_,a,rfl⟩,⟨_,b,rfl⟩,rfl⟩ := h
  exact ⟨_,_,a,b,rfl⟩

variable {p : Offer C H (T ×ₗ K)} {q : Offer C H (T ×ₗ L)}

namespace Probe

lemma against_one {x : Probe H d .one A} (hx : x.Legal w.t w.k) (T : Label I) :
    (x.against (T := T) .one).Same w (x.pull fun _ _ => ()) := by
  have e : x.against (T := T) .one =
      (x.pull (K := T) fun _ _ => ()).prepend .one :=
    congrArg (mk _) (funext fun _ => funext fun _ => finsum_unique _)
  rw [e]
  exact same_prepend_one (hx.pull _)

omit [QLinear C] [Zero H] in
lemma pair_sum (x : Probe H d (T ×ₗ K) A) (y : Probe H d (T ×ₗ L) B) :
    x.sum.pair y.sum = ((x.pull (key₁ T K L)).pair (y.pull (key₂ T K L))).sum := by
  refine congrArg (mk _) (funext fun i => funext fun t => ?_)
  change Jack.pair (∑ᶠ k, x.run i (t,k)) (∑ᶠ l, y.run i (t,l)) =
    ∑ᶠ z : K i × L i, Jack.pair (x.run i (t,z.1)) (y.run i (t,z.2))
  rw [finsum_prod,Jack.pair,finsum_tMap,Mor.finsum_seq,Mor.seq_finsum]
  refine finsum_congr fun k => ?_
  rw [tMap_finsum,Mor.finsum_seq,Mor.seq_finsum]
  rfl

lemma against_pair {x : Probe H d K A} {y : Probe H d L B}
    (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k)
    (hp : p.Legal w.t w.k) (hq : q.Legal w.t w.k) :
    (((at₁ x L).pair (at₂ K y)).against (auditPair p q)).Same w
      ((x.against p).pair (y.against q)) := by
  unfold against
  rw [pair_sum]
  let r : (T ×ₗ K ×ₗ L).Arr K := fun _ z => z.2.1
  let s : (T ×ₗ K ×ₗ L).Arr L := fun _ z => z.2.2
  exact (same_prepend_pair (hx.pull r) (hy.pull s)
    (hp.pull (key₁ T K L)) (hq.pull (key₂ T K L))).sum

end Probe

variable {W : H × ℝ → Prop}

lemma panel_audit (P : Ports C) (onP : ∀ j, W (0,P.time j))
    (m : Modest w.t S) (x : Probe H d S (cable w.t P)) (h : Panel w.t w.k P x) :
    ∃ (R : Audit (H × ℝ) S) (y : Probe H d R.K (cable w.t P)),
      R.Valid w.t W ∧ Panel w.t w.k P y ∧ x = y.pull R.query ∧
      ∀ ⦃T⦄ (p : Offer C H (T ×ₗ R.K)), (R.desk.play w).permits p →
        ∃ z, Panel w.t w.k P z ∧ (y.against p).Same w z := by
  induction P using Ports.induction with
  | one =>
    refine ⟨.one,.one,Audit.valid_one ..,.one,h.as_one,?_⟩
    intro T p v
    cases v
    exact ⟨_,.one,Probe.against_one Probe.legal_one T⟩
  | leaf X s c =>
    refine ⟨.leaf (0,s),x,Audit.valid_leaf m (onP ()),h,rfl,?_⟩
    obtain ⟨k,v,rfl⟩ := h.as_leaf
    rintro T _ ⟨g,a,_,rfl⟩
    obtain ⟨l,b,e⟩ := (v.pull (K := T ×ₗ S) (fun _ => Prod.snd)).absorb (w := w) a s c
    exact ⟨_,.leaf X s c b.sum,e.sum⟩
  | pair P Q u v =>
    obtain ⟨x,y,a,b,rfl⟩ := h.as_pair
    obtain ⟨R,x',r,hx,rfl,g⟩ := u (fun j => onP (.inl j)) x a
    obtain ⟨U,y',s,hy,rfl,g'⟩ := v (fun j => onP (.inr j)) y b
    refine ⟨_,(at₁ x' U.K).pair (at₂ R.K y'),r.pair s,(hx.pull _).pair (hy.pull _),rfl,?_⟩
    intro T o c
    obtain ⟨p,q,hp,hq,rfl⟩ := audit_split R U c
    obtain ⟨_,k,e⟩ := g p hp
    obtain ⟨_,l,f⟩ := g' q hq
    exact ⟨_,k.pair l,(Probe.against_pair hx.legal hy.legal
      ((R.desk.play w).legal hp) ((U.desk.play w).legal hq)).trans (e.pair f)⟩

abbrev ev₁ (T M K L : Label I) : ((T ×ₗ M) ×ₗ K ×ₗ L).Arr (T ×ₗ K) :=
  fun _ z => (z.1.1,z.2.1)

abbrev ev₂ (T M K L : Label I) : ((T ×ₗ M) ×ₗ K ×ₗ L).Arr (T ×ₗ L) :=
  fun _ z => (z.1.1,z.2.2)

omit [QLinear C] [Zero H] in
lemma deliver_sum (x : Probe H .send (T ×ₗ K) A) (y : Probe H .take (T ×ₗ L) B)
    (f : Payload M A B) :
    deliver f x.sum y.sum =
      (Probe.attach (L := (T ×ₗ M) ×ₗ K ×ₗ L)
        (fun i z => f i z.1.2) (x.pull (ev₁ T M K L)) (y.pull (ev₂ T M K L))).sum := by
  refine congrArg (Offer.mk _) (funext fun i => funext fun l => ?_)
  change Jack.attach (f i l.2) (∑ᶠ k, x.run i (l.1,k)) (∑ᶠ u, y.run i (l.1,u)) =
    ∑ᶠ z : K i × L i, Jack.attach (f i l.2) (x.run i (l.1,z.1)) (y.run i (l.1,z.2))
  rw [finsum_prod, Jack.attach,finsum_tMap,Mor.finsum_seq]
  refine finsum_congr fun k => ?_
  rw [Mor.seq_finsum,Mor.seq_finsum,tMap_finsum,Mor.seq_finsum,Mor.seq_finsum]
  rfl

lemma deliver_against {x : Probe H .send K A} {y : Probe H .take L B}
    (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k)
    (hp : p.Legal w.t w.k) (hq : q.Legal w.t w.k)
    (f : Payload M A B)
    (v : (deliver f (at₁ x L) (at₂ K y)).Legal w.t w.k) :
    ((deliver f (at₁ x L) (at₂ K y)).against (auditPair p q)).Twin w
      (deliver f (x.against p) (y.against q)) := by
  unfold Probe.against
  rw [deliver_sum]
  let N := (T ×ₗ M) ×ₗ K ×ₗ L
  refine Offer.Twin.sum ((Offer.twin_comm (v.pull (K := N) (fun _ z => (z.2,z.1.2)))
    ((hp.pull (ev₁ T M K L)).pair (hq.pull (ev₂ T M K L)))).trans ?_)
  exact Probe.attach_prepend (L := N) (fun i z => f i z.1.2)
    (hx.pull (K := N) fun _ z => z.2.1) (hy.pull (K := N) fun _ z => z.2.2)
    (hp.pull (ev₁ T M K L)) (hq.pull (ev₂ T M K L))

public theorem auditJobs (w : World I C H) : AuditJobs w := by
  intro W P Q wp wq L _ f S m o ho
  obtain ⟨x,y,a,b,rfl⟩ := ho
  obtain ⟨R,x',r,hx,rfl,g⟩ := panel_audit P wp m x a
  obtain ⟨U,y',s,hy,rfl,g'⟩ := panel_audit Q wq m y b
  have v : (parcel w.t P Q f (at₁ x' U.K) (at₂ R.K y')).Legal w.t w.k :=
    legal_parcel _ _ _ _ (hx.pull _) (hy.pull _)
  refine ⟨_,_,r.pair s,v,rfl,?_⟩
  intro T o c
  obtain ⟨p,q,hp,hq,rfl⟩ := audit_split R U c
  obtain ⟨_,k,e⟩ := g p hp
  obtain ⟨_,l,j⟩ := g' q hq
  let π : (T ×ₗ words w.t L).Arr T := fun _ => Prod.fst
  exact ⟨_,parcel_permits _ k l,(deliver_against hx.legal hy.legal
    ((R.desk.play w).legal hp) ((U.desk.play w).legal hq) (load w.t P Q f) v).trans
      ((e.pull π).attach (j.pull π) _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# The unit and tensor simulations
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

lemma parcel_unit (L : Type) [Finite L] (S : Label I) :
    (parcel w.t .one .one (fun _ : L => aid _) (S := S) .one .one).Twin w .one := by
  have e : load w.t (.one : Ports C) .one (fun _ : L => aid _) = fun _ _ => aid _ := by
    funext i l
    exact batch_aid .one _
  unfold parcel
  rw [e]
  exact Probe.attach_one ..

variable {L K : Type} [Finite L] [Finite K]
variable (P Q P' Q' : Ports C) (f : L → Mor P.obj Q.obj) (g : K → Mor P'.obj Q'.obj)

abbrev projectL (t : Timer I) : (words t (L × K)).Arr (words t L) :=
  fun _ l p => (l p).1

abbrev projectR (t : Timer I) : (words t (L × K)).Arr (words t K) :=
  fun _ l p => (l p).2

abbrev pullTickets {S A B : Label I} (o : Offer C H (S ×ₗ A)) (q : B.Arr A) :
    Offer C H (S ×ₗ B) :=
  o.pull fun i l => (l.1,q i l.2)

lemma parcel_pair {S : Label I} {x : Probe H .send S (cable w.t P)}
    {y : Probe H .take S (cable w.t Q)}
    {x' : Probe H .send S (cable w.t P')}
    {y' : Probe H .take S (cable w.t Q')}
    (a : Panel w.t w.k P x) (b : Panel w.t w.k Q y)
    (a' : Panel w.t w.k P' x') (b' : Panel w.t w.k Q' y') :
    (parcel w.t (P ⊗ₚ P') (Q ⊗ₚ Q')
      (fun i : L × K => f i.1 ⊗ₐ g i.2) (x.pair x') (y.pair y')).Twin w
      ((pullTickets (parcel w.t P Q f x y) (projectL _)).pair
        (pullTickets (parcel w.t P' Q' g x' y') (projectR _))) := by
  let l := projectL (L := L) (K := K) w.t
  let r := projectR (L := L) (K := K) w.t
  have e : load w.t (P ⊗ₚ P') (Q ⊗ₚ Q') (fun i : L × K => f i.1 ⊗ₐ g i.2) =
      fun i j => load w.t P Q f i (l i j) ⊗ₐ load w.t P' Q' g i (r i j) := by
    funext i j
    exact batch_tensor P Q P' Q' _ (fun p => f (j p).1) (fun p => g (j p).2)
  unfold parcel
  rw [e]
  let p : (S ×ₗ words w.t (L × K)).Arr S := fun _ => Prod.fst
  exact Probe.attach_pair (L := S ×ₗ words w.t (L × K)) (fun i j => load w.t P Q f i (l i j.2))
    (fun i j => load w.t P' Q' g i (r i j.2)) (a.legal.pull p) (b.legal.pull p)
    (a'.legal.pull p) (b'.legal.pull p)

public theorem contracts (w : World I C H) : Contracts w where
  unit L _ := by
    constructor
    · rintro S _ ⟨_,_,x,y,rfl⟩
      rw [x.as_one,y.as_one]
      exact ⟨_,rfl,parcel_unit L S⟩
    · intro S _ h
      cases h
      exact ⟨_,parcel_permits _ .one .one,(parcel_unit L S).symm⟩
  tensor P Q P' Q' _ _ _ _ f g := by
    rw [Player.par,Player.pull_mul,Player.pull_pull,Player.pull_pull]
    constructor
    · rintro _ _ ⟨_,_,x,y,rfl⟩
      obtain ⟨_,_,a,a',rfl⟩ := x.as_pair
      obtain ⟨_,_,b,b',rfl⟩ := y.as_pair
      exact ⟨_,((parcel_permits f a b).pull _).mul ((parcel_permits g a' b').pull _),
        parcel_pair _ _ _ _ f g a b a' b'⟩
    · rintro _ _ ⟨_,_,⟨_,⟨_,_,a,b,rfl⟩,rfl⟩,⟨_,⟨_,_,a',b',rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,parcel_permits _ (a.pair a') (b.pair b'),
        (parcel_pair _ _ _ _ f g a b a' b').symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
