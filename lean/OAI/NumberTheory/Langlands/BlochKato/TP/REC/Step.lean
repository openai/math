module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Same
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Port

/-!
# Actions on ports by meromorphic representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio Fabric.Op

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K L : Set D} {a b c r s t r' s' : D} {J : Type}
  {C : AddSubmonoid D}

variable {d e e' : ℕ → D}

/-- A meromorphic action can be performed if for every output depth, some
representative fits for some input depth. -/
def Feasible (C : AddSubmonoid D) (f : Mat F J K r) (d e : ℕ → D) : Prop :=
  ∀ m, ∃ n s, ∃ (g : Mat F J K s), Same C f g ∧ d n + s ≤ e m

variable [Fintype J]

def Jump (C : AddSubmonoid D) (f : Mat F J K r)
    (u : Port F J K d) (w : J → (F.slot K a).H 1) : Prop :=
  ∃ n s, ∃ (g : Mat F J K s) (p : d n + s ≤ a), Same C f g ∧ mh g 1 p (u.val n) = w

/-- Action at every depth. -/
def Step (C : AddSubmonoid D) (f : Mat F J K r)
    (u : Port F J K d) (v : Port F J K e) : Prop :=
  ∀ m, Jump C f u (v.val m)

variable {f : Mat F J K r} {g : Mat F J K s}
  {u u' : Port F J K d} {v v' : Port F J K e}

lemma Jump.down {w : J → (F.slot K a).H 1}
    (h : Jump C f u w) (p : a ≤ b) :
    Jump C f u (fun j => (F.up K p).H 1 (w j)) := by
  obtain ⟨n,_,g,q,s,rfl⟩ := h
  exact ⟨n,_,g,q.trans p,s,(mh_post ..).symm⟩

lemma Jump.unique (anti : Antitone d) (strong : Strong C F K)
    {w w' : J → (F.slot K a).H 1}
    (h : Jump C f u w) (h' : Jump C f u w') : w = w' := by
  obtain ⟨n,_,g,p,s,rfl⟩ := h
  obtain ⟨m,_,g',p',s',rfl⟩ := h'
  let hn := anti (le_max_left n m)
  let hm := anti (le_max_right n m)
  conv_lhs => rw [← funext (u.property hn), mh_pre]
  conv_rhs => rw [← funext (u.property hm), mh_pre]
  rw [(s.symm.trans s').mh_eq strong _ ((add_le_add_left hm _).trans p')]

lemma Feasible.step (h : Feasible C f d e)
    (anti : Antitone d) (strong : Strong C F K)
    (u : Port F J K d) :
    ∃ v : Port F J K e, Step C f u v := by
  have this (m) : ∃ w : J → (F.slot K (e m)).H 1, Jump C f u w := by
    obtain ⟨n,_,g,s,p⟩ := h m
    exact ⟨_,n,_,g,p,s,rfl⟩
  choose v hv using this
  have keeps : Keeps v := fun n m p =>
    congrFun (Jump.unique anti strong ((hv n).down p) (hv m))
  exact ⟨⟨v, keeps⟩, hv⟩

namespace Step

lemma unique (anti : Antitone d) (strong : Strong C F K)
    (h : Step C f u v) (h' : Step C f u v') : v = v' :=
  Subtype.ext (funext fun m => Jump.unique anti strong (h m) (h' m))

lemma eval (anti : Antitone d) (strong : Strong C F K)
    (h : Step C f u v) (same : Same C f g) {n m} (p : d n + s ≤ e m) :
    mh g 1 p (u.val n) = v.val m :=
  Jump.unique anti strong ⟨n,_,g,p,same,rfl⟩ (h m)

lemma same (h : Step C f u v) (same : Same C f g) : Step C g u v := by
  intro m
  obtain ⟨n,_,k,p,s,q⟩ := h m
  exact ⟨n,_,k,p,same.symm.trans s,q⟩

lemma id [DecidableEq J] (u : Port F J K d) :
    Step C (mid F K J) u u := by
  intro m
  refine ⟨m,_,_,(add_zero _).le,Same.refl _,funext fun j => ?_⟩
  rw [mh_mid]
  exact u.property le_rfl _

lemma comp {w : Port F J K e'}
    (h : Step C g v w) (h' : Step C f u v) : Step C (mcomp g f) u w := by
  intro m
  obtain ⟨n,_,g',p,s,q⟩ := h m
  obtain ⟨l,_,f',p',s',q'⟩ := h' n
  refine ⟨l,_,mcomp g' f',?_,s.comp s',?_⟩
  · rw [← add_assoc]; exact (add_le_add_left p' _).trans p
  · rw [mh_mcomp _ _ _ p' p, LinearMap.comp_apply, q', q]

lemma restrict (h : Step C f u v) (k : F.Covers K L) :
    Step C (mrestrict f k) (restrict k u) (restrict k v) := by
  intro m
  obtain ⟨n,_,g,p,s,q⟩ := h m
  refine ⟨n,_,mrestrict g k,p,s.restrict k,?_⟩
  change mh _ _ _ (fun j => (k.map _).H 1 (u.val n j)) =
    (fun j => (k.map _).H 1 (v.val m j))
  rw [mh_mrestrict, q]

lemma add (anti : Antitone d) (strong : Strong C F K)
    (h : Step C f u v) (h' : Step C f u' v') :
    Step C f (u + u') (v + v') := by
  intro m
  obtain ⟨n,_,g,p,s,q⟩ := h m
  refine ⟨n,_,g,p,s,?_⟩
  change mh _ _ _ (u.val n + u'.val n) = v.val m + v'.val m
  rw [map_add, q, h'.eval anti strong s]

end Step

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
