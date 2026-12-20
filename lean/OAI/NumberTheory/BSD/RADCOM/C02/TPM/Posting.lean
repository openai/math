module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Twist
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ledger

/-!
# Scaling and convexity on placements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)
open OAI.NumberTheory.RankCircuits
open scoped Classical

variable {K S I : Type} [Field K]

def keep {I' : Type} (f : I → I') (x : Ray × I) := (x.1, f x.2)

variable [MetricSpace S] [Zero S] [SMul ℝ S]
variable {P : Parent S K}

namespace Parent

variable (P)

lemma radius (j) (x : Duet S ℝ) : dist 0 (P.fold j x) = dist 0 x := by
  rw [← (P.cone j).zero, (P.cone j).isom.dist_eq]

lemma radius_base (x : S) : dist 0 (P.base x) = dist 0 x := by
  rw [← P.common (Classical.arbitrary P.J), P.radius,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
  change dist 0 x ^ 2 + dist (0:ℝ) 0 ^ 2 = _
  simp

lemma zero_base : P.base 0 = 0 := by simpa [eq_comm] using P.radius_base 0

def place (f : I → Duet S ℝ) : Option (P.J × I) → P.Y
  | none => 0
  | some (j,i) => P.fold j (f i)

end Parent

namespace Bench

variable (t : Bench P)
variable {X : t.D → Type}

abbrev envelope (L : ∀ d, Layout (Ray × I) (X d)) : Layout (Option (P.J × I)) (t.Zone X) :=
  .pi fun d => .pi fun _ => (L d).map (fun x => some (t.j d,x.2))

abbrev addressee (L : ∀ d, Layout (Ray × I) (X d)) :=
  (Layout.atom none t.A).prod (t.envelope L)

def send (x : t.D → Obj K (Ray × I)) (f : I → Duet S ℝ) :=
  t.ω (fun d => Obj.map (keep f) (x d))

lemma postage_real [∀ d, Finite (X d)]
    (L : ∀ d, Layout (Ray × I) (X d)) (T : ∀ d, X d → K)
    (f : I → Duet S ℝ) :
    t.send (fun d => entry (L d) (T d)) f =
      P.H.ice.real ((t.addressee L).map (P.place f)) (t.twist L T) := by
  simp only [send,← entry_map,ω_entry,play,addressee,envelope,
    Layout.map_prod,Layout.map_atom,Layout.map_pi,lay, ← Layout.map_comp]
  unfold twist
  simp only [shuffle_map _ _ (keep f) (fun _ => rfl)]
  rfl

variable (x : t.D → Obj K (Ray × I))

lemma seam (a : S) :
    t.send x (fun _ => WithLp.toLp _ (a,0)) ≤ dist 0 a * logsize t.A := by
  obtain ⟨_,_,L,T,rfl⟩ := reps x
  let f (_ : I) := WithLp.toLp 2 (a,(0:ℝ))
  let c (_ : Option (P.J × I)) := P.base a
  have e : (t.envelope L).map (P.place f) = (t.envelope L).map c := by
    simp only [envelope, Layout.map_pi, ← Layout.map_comp,
      Function.comp_def, Parent.place, f, P.common, c]
  have z : P.H.ice.real (((Layout.atom (P.base a) _).prod ((t.envelope L).map c)))
      (t.twist L T) = 0 := by
    have : P.H.ice.real ((t.addressee L).map c) (t.twist L T) = 0 := by
      unfold c; rw [ Layout.map_const,P.H.ice.atom]
    rwa [addressee,Layout.map_prod,Layout.map_atom] at this
  rw [postage_real,addressee,Layout.map_prod,Layout.map_atom,e]
  have h := (abs_le.mp (P.H.ice.move_leg_left ((t.envelope L).map c) (t.twist L T)
    0 (P.base a))).2
  rwa [z,sub_zero,P.H.exact_dist,P.radius_base] at h

lemma origin : t.send x (fun _ => 0) = 0 := by
  refine le_antisymm ((t.seam x 0).trans (by simp)) (t.ω_nn _)

lemma one : t.ω (fun _ => 1) = 0 := by
  simpa only [send,map_one] using t.origin (I := Unit) (fun _ => 1)

lemma mid {f g z : I → Duet S ℝ}
    (h : ∀ i, dist (f i) (z i) = dist (f i) (g i)/2 ∧
      dist (z i) (g i) = dist (f i) (g i)/2) :
    t.send x z ≤ (1-1/2) * t.send x f + (1/2) * t.send x g := by
  obtain ⟨_,_,_,_,rfl⟩ := reps x
  simp only [postage_real]
  refine P.H.ice.joint _ _ _ _ _ ⟨by norm_num,by norm_num⟩ ?_
  rintro (_|⟨j,i⟩) -
  · exact P.H.ice.refl ..
  · simp only [Ice.Between, Parent.place, P.H.exact_dist, (P.cone j).isom.dist_eq,
      (h i).1,(h i).2]
    constructor <;> ring

variable (G : Charts S)
include G

lemma stretch (f : I → Duet S ℝ) {r : ℝ} (hr : 0 < r) :
    t.send x (fun i => r • f i) = r * t.send x f := by
  obtain ⟨_,_,_,_,rfl⟩ := reps x
  have e : P.place (fun i => r • f i) = (r • ·) ∘ P.place f := by
    funext k
    rcases k with (_ | ⟨j,i⟩)
    · let h := P.cone (Classical.arbitrary P.J)
      change (0 : P.Y) = r • (0:P.Y)
      rw [← h.zero, ← h.smul r hr.le, (G.prod Charts.euclidean).smul_zero hr.le]
    · exact (P.cone j).smul r hr.le _
  rw [postage_real, postage_real, e, Layout.map_comp, P.H.hom _ _ hr]

lemma stretch_ω (x : t.D → Obj K (Pages S)) {r : ℝ} (hr : 0 < r) :
    t.ω (fun d => Obj.map (dilate r) (x d)) = r * t.ω x := by
  have h := t.stretch x G id hr
  unfold send at h
  rw [show keep (id : Duet S ℝ → _) = id from rfl] at h
  simpa only [Obj.map_id] using! h

omit G

def place3 {J : Type} (f g h : I → J) : (I ⊕ (I ⊕ I)) → J :=
  Sum.elim f (Sum.elim g h)

def pack3 (x y z : Obj K (Ray × I)) : Obj K (Ray × (I ⊕ (I ⊕ I))) :=
  Obj.map (keep Sum.inl) x *
    (Obj.map (keep (Sum.inr ∘ Sum.inl)) y * Obj.map (keep (Sum.inr ∘ Sum.inr)) z)

lemma send_pack3 (x y z : t.D → Obj K (Ray × I)) (f g h : I → Duet S ℝ) :
    t.send (fun d => pack3 (x d) (y d) (z d)) (place3 f g h) =
    t.ω (fun d => Obj.map (keep f) (x d) *
      (Obj.map (keep g) (y d) * Obj.map (keep h) (z d))) := by
  simp only [send,pack3,map_mul,Obj.map_map]
  rfl

lemma twice_mid {Z : Type} [MetricSpace Z] [Zero Z] [SMul ℝ Z]
    (g : Charts Z) (x : Z) :
    dist 0 x = dist 0 ((2:ℝ) • x) / 2 ∧
      dist x ((2:ℝ) • x) = dist 0 ((2:ℝ) • x)/2 := by
  obtain ⟨_,_,_,_,_,hi,hz,hs,⟨v,rfl⟩,-⟩ := g x x
  rw [← hs _ zero_le_two, ← hz, hi.dist_eq, hi.dist_eq, hi.dist_eq]
  rw [show dist v ((2:ℝ) • v) = ‖v‖ by rw [dist_comm,two_smul,dist_self_add_left]]
  simp [norm_smul]

include G in
lemma trade (x y : t.D → Obj K (Pages S)) :
    t.ω (fun d => (x d)^2 * y d) ≤ t.ω (fun d => Obj.map (dilate 2) (x d) * y d) := by
  let f := place3 (fun _ => (0 : Duet S ℝ)) ((2:ℝ) • ·) id
  let g := place3 ((2:ℝ) • ·) (fun _ => (0 : Duet S ℝ)) id
  have hmid (i) :
      dist (f i) (place3 id id id i) = dist (f i) (g i) / 2 ∧
      dist (place3 id id id i) (g i) = dist (f i) (g i) / 2 := by
    rcases i with i | i | i
    · exact twice_mid (G.prod Charts.euclidean) i
    · rw [dist_comm, dist_comm (f _), dist_comm _ (g _)]
      exact (twice_mid (G.prod Charts.euclidean) i).symm
    · simp [f,g,place3]
  have h := t.mid (fun d => pack3 (x d) (x d) (y d)) hmid
  simp only [f,g,send_pack3, show keep (id : Duet S ℝ → _) = id from rfl, Obj.map_id] at h
  let o (d) := Obj.map (keep (fun _ => (0 : Duet S ℝ))) (x d)
  let z (d) := Obj.map (dilate 2) (x d)
  change _ ≤ (1 - 1 / 2) * t.ω (fun d => o d * (z d * y d)) +
    1/2 * t.ω (fun d => z d * (o d * y d)) at h
  rw [funext (fun d => mul_left_comm (z d) (o d) (y d)),
    ← add_mul, sub_add_cancel, one_mul] at h
  simp only [sq,mul_assoc]
  exact h.trans ((t.sub o (fun d => z d * y d)).trans
    (by rw [show t.ω o = 0 from t.origin x, zero_add]))

end Bench
end OAI.NumberTheory.BSD.RADCOM.TPM
