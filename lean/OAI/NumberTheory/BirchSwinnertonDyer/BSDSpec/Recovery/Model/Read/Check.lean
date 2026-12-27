module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Assembly

/-!
# Compiling the smooth atlas and primary test
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read
open Data FP

variable {A : Type} [CommRing A] (w : Sym → A)

/-! ## Smooth charts -/

def rootE (n : ℕ) (z : E) (r : Root) := markE n z (headTerms n r)

def marksV (n m : ℕ) (z : E) (s : List Script) (x : Row) :=
  build m (fun j => markE n z (s.getD j []) x)

def tail (n : ℕ) (x : Row) := build n (fun j => get (n+1) x (j+1))

def patch (M : Data) (i : ℕ) (x : Row) :=
  both (eqn (get M.n x i) (const 1)) (lies M x)

def onPatch (M : Data) (z : E) (i : ℕ) (h : Script) (x : Row) :=
  both (patch M i (tail M.n x))
    (eqn (mul (markE M.n z h (tail M.n x)) (get (M.n+1) x 0)) (const 1))

def onSurface (n : ℕ) (z : E) (s : Surface) (x : Row) :=
  both (zero (rootE n z s.1 (tail n x)))
    (eqn (mul (markE n z s.2 (tail n x)) (get (n+1) x 0)) (const 1))

def travel (M : Data) (z : E) (i : ℕ) (p : Page) (x y : Row) :=
  let send := marksV (M.n+1) (M.g+1) z p.2.2.1
  let recv := marksV (M.g+1) (M.n+1) z p.2.2.2
  both
    (imp (onPatch M z i p.1 x)
      (both (onSurface M.g z (pageSurface p) (send x)) (eqV (M.n+1) (recv (send x)) x)))
    (imp (onSurface M.g z (pageSurface p) y)
      (both (onPatch M z i p.1 (recv y)) (eqV (M.g+1) (send (recv y)) y)))

def simple (n : ℕ) (z : E) (s : Surface) (x y : Row) :=
  imp (onSurface n z s x) <| imp (zero (rootE n z s.1 y)) <|
  imp (allN n fun j => eqn (get n y (j+1)) (get n (tail n x) (j+1))) <|
  imp (zero (pow (sub (get n y 0) (get n (tail n x) 0)) 2))
      (eqn (get n y 0) (get n (tail n x) 0))

def soundPage (M : Data) (N i : ℕ) (p : Page) :=
  let z := sym (0,0)
  imp (invEq N z) <| both
    (travel M z i p (vars (M.n+1) 1) (vars (M.g+1) 2))
    (simple M.g z (pageSurface p) (vars (M.g+1) 1) (vars M.g 2))

def cover (M : Data) (N i : ℕ) (ps : List Page) :=
  let z := sym (0,0)
  let x := vars M.n 1
  imp (invEq N z) <| imp (patch M i x)
    (someOf (ps.map fun p => neg (zero (markE M.n z p.1 x))))

@[simp] lemma val_rootE (n z r x) :
    val w (rootE n z r x) = root (val w z) r (point w n x) := val_markE ..

@[simp] lemma point_marksV (n m z s x) :
    point w m (marksV n m z s x) = marks (val w z) s (point w n x) := by
  ext; simp [marksV,marks,point_build]

@[simp] lemma var_zero (n) : var n 0 = 0 := var_val 0
@[simp] lemma var_add_one {n} (j : Fin n) : var n (j.val+1) = j.succ := var_val j.succ

@[simp] lemma point_tail (n x) :
    point w n (tail n x) = rowTail (point w (n+1) x) := by
  ext; simp [tail,rowTail,point_build]

@[simp] lemma yes_patch (M i x) :
    Yes w (patch M i x) ↔ M.Patch (var M.n i) (point w M.n x) := by
  simp [patch,Patch]

@[simp] lemma yes_onPatch (M z i h x) :
    Yes w (onPatch M z i h x) ↔ M.OnPatch (val w z) (var M.n i) h (point w (M.n+1) x) := by
  simp [onPatch,OnPatch]

@[simp] lemma yes_onSurface (n z s x) :
    Yes w (onSurface n z s x) ↔ OnSurface (val w z) s (point w (n+1) x) := by
  simp [onSurface,OnSurface]

@[simp] lemma yes_travel (M z i p x y) :
    Yes w (travel M z i p x y) ↔
      M.Travel (val w z) (var M.n i) p (point w (M.n+1) x) (point w (M.g+1) y) := by
  simp [travel,Travel,send,recv]

@[simp] lemma yes_simple (n z s x y) :
    Yes w (simple n z s x y) ↔
      Simple (val w z) s (point w (n+1) x) (point w n y) := by
  simp [simple,Simple]

lemma soundPage_iff (M N i p) :
    Rings (soundPage M N i p) ↔ M.SoundPage N (var M.n i) p := by
  simp only [Rings,soundPage,yes_imp,yes_invEq,yes_both,yes_travel,yes_simple,val_sym]
  constructor
  · intro h B _ z hz
    constructor
    · intro x y
      simpa using (h B (pack [fun _ => z,pad x,pad y]) hz).1
    · intro x y
      simpa using (h B (pack [fun _ => z,pad x,pad y]) hz).2
  · intro h B _ v hz
    obtain ⟨ht,hs⟩ := h B _ hz
    exact ⟨ht ..,hs _ _⟩

lemma atlas_iff (M N i ps) :
    AllIn ps (fun p => Rings (soundPage M N i p)) ∧ Fields (cover M N i ps) ↔
      M.Atlas N (var M.n i) ps := by
  simp only [Atlas,AllIn,soundPage_iff,Fields,cover,yes_imp,yes_invEq,val_sym,yes_patch,
    yes_any,yes_neg,yes_zero,val_markE]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h B _ z hz x
    simpa using h B (pack [fun _ => z,pad x]) hz
  · intro h B _ v hz
    exact h B _ hz _

@[fun_prop] lemma r_pageSurface : R pageSurface := by
  unfold pageSurface; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_headTerms : R (fun x : ℕ × Root => headTerms x.1 x.2) := by
  unfold headTerms; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_rootE : R (fun x : ℕ × E × Root × Row => rootE x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold rootE; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_marksV : R (fun x : ℕ × ℕ × E × List Script × Row => marksV x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold marksV; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_tail : R (fun x : ℕ × Row => tail x.1 x.2) := by
  unfold tail; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_patch : R (fun x : Data × ℕ × Row => patch x.1 x.2.1 x.2.2) := by
  unfold patch; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_onPatch : R (fun x : Data × E × ℕ × Script × Row => onPatch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold onPatch; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_onSurface : R (fun x : ℕ × E × Surface × Row => onSurface x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold onSurface; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_travel : R (fun x : Data × E × ℕ × Page × Row × Row => travel x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  dsimp only [travel]; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_simple : R (fun x : ℕ × E × Surface × Row × Row => simple x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold simple; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_soundPage : R (fun x : Data × ℕ × ℕ × Page => soundPage x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold soundPage; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_cover : R (fun x : Data × ℕ × ℕ × List Page => cover x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold cover; with_reducible_and_instances fun_prop


/-- Total-index version of Atlas. -/
def AtlasN (M : Data) (N i : ℕ) : List Page → Prop := M.Atlas N (var M.n i)

@[fun_prop] lemma re_AtlasN :
    RE (fun x : Data × ℕ × ℕ × List Page => AtlasN x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  simp_rw [AtlasN,← atlas_iff]
  with_reducible_and_instances fun_prop

/-! ## Primary test -/

def nodeV (n : ℕ) (l : List ℕ) := build n fun j => num (l.getD j 0)

def factorE (n : ℕ) (s : Surface) (k : ℕ) (x : Row) :=
  sum ((List.range (support n s).length).map fun j =>
    mul (sym (k,j)) (prod (((support n s).getD j []).map (get n x))))

def together (n : ℕ) (z : E) (s : Surface) (x y : Row) :=
  imp (onSurface n z s x) <| imp (onSurface n z s y) <|
  imp
    (every ((grid n s).map fun l =>
      eqn (mul (factorE n s 1 (nodeV n l)) (factorE n s 2 (nodeV n l)))
        (rootE n z s.1 (nodeV n l))))
    (zero (mul (factorE n s 1 (tail n x)) (factorE n s 2 (tail n y))))

def primary (N n : ℕ) (s : Surface) :=
  let z := sym (0,0)
  imp (invEq N z) (together n z s (vars (n+1) 3) (vars (n+1) 4))

@[simp] lemma point_nodeV (n l) : point w n (nodeV n l) = node l := by
  ext; simp [nodeV,node,point_build]

@[simp] lemma val_factorE (n s k x) :
    val w (factorE n s k x) = factor s (fun j => w (k,j)) (point w n x) := by
  simp [factorE,Data.factor,evalTerms,factorTerms,Function.comp_def]

@[simp] lemma yes_together (n z s x y) :
    Yes w (together n z s x y) ↔
      Together (val w z) s (fun j => w (1,j)) (fun j => w (2,j))
        (point w (n+1) x) (point w (n+1) y) := by
  simp [together,Together]

lemma primary_iff (N n s) :
    Char0 (primary N n s) ↔ Primary N n s := by
  simp only [Char0,primary,yes_imp,yes_invEq,yes_together,val_sym]
  constructor
  · intro h B _ _ z hz a b x y
    simpa using h B (pack [fun _ => z,a,b,pad x,pad y]) hz
  · intro h B _ _ v hz
    exact h B _ hz _ _ _ _

@[fun_prop] lemma r_words : R (fun x : ℕ × ℕ => words x.1 x.2) := by
  refine R.rec_of_step (n := Prod.snd) (fun x : ℕ × ℕ => words x.1)
    (fun x _ l => [] :: (List.range x.1).flatMap (fun j => l.map (j :: ·))) ?_ ?_ ?_ ?_
  · with_reducible_and_instances fun_prop
  · simp_rw [words]; fun_prop
  · fun_prop
  · intro x i _; rw [words]

@[fun_prop] lemma r_reach : R (fun x : ℕ × Surface => reach x.1 x.2) := by
  unfold reach; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_support : R (fun x : ℕ × Surface => support x.1 x.2) := by
  unfold support; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_grid : R (fun x : ℕ × Surface => grid x.1 x.2) := by
  unfold grid; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_nodeV : R (fun x : ℕ × List ℕ => nodeV x.1 x.2) := by
  unfold nodeV; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_factorE : R (fun x : ℕ × Surface × ℕ × Row => factorE x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold factorE; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_together : R (fun x : ℕ × E × Surface × Row × Row => together x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold together; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_primary : R (fun x : ℕ × ℕ × Surface => primary x.1 x.2.1 x.2.2) := by
  unfold primary; with_reducible_and_instances fun_prop

@[fun_prop] lemma re_Primary : RE (fun x : ℕ × ℕ × Surface => Primary x.1 x.2.1 x.2.2) := by
  simp_rw [← primary_iff]
  with_reducible_and_instances fun_prop

/-! ## Meeting -/

def scale (n : ℕ) (u : E) (x : Row) :=
  build n fun j => mul u (get n x j)

def crosses (M : Data) (z : E) (a : Album) (x : Row) (u : E) :=
  both (ok M x) <| allN (M.n+1) fun i =>
    every ((a.getD i []).map fun p =>
      both (neg (zero (get M.n x i))) <|
        imp (eqn (mul u (get M.n x i)) (const 1))
          (neg (zero (markE M.n z p.1 (scale M.n u x)))))

def meeting (M : Data) (N : ℕ) (a : Album) (r : Ribbon) :=
  let z := sym (0,0)
  let z' := sym (1,0)
  let t := vars 0 2
  imp (invEq N z) <| imp (invEq (r.1+1) z') <|
    imp (zero (rootE 0 z' r.2.1 t)) (crosses M z a (marksV 0 M.n z' r.2.2 t) (sym (3,0)))

@[simp] lemma point_scale (n u x) :
    point w n (scale n u x) = val w u • point w n x := by
  ext; simp [scale,point_build]

@[simp] lemma yes_crosses (M z a x u) :
    Yes w (crosses M z a x u) ↔ M.Crosses (val w z) a (point w M.n x) (val w u) := by
  simp [crosses,Crosses,leaf]

lemma meeting_iff (M N a r) :
    Char0 (meeting M N a r) ↔ M.Meeting N a r := by
  simp only [Char0,meeting,yes_imp,yes_invEq,yes_zero,val_rootE,yes_crosses,
    point_marksV,val_sym,Nat.cast_add,Nat.cast_one]
  constructor
  · intro h B _ _ z z' hz hz' t ht u
    have f := h B (pack [fun _ => z, fun _ => z',pad t,fun _ => u]) hz hz'
    simp only [pack_apply,point_pack] at f
    simp at f
    exact f ht
  · intro h B _ _ v hz hz' ht
    exact h B _ _ hz hz' _ ht _

@[fun_prop] lemma r_scale : R (fun x : ℕ × E × Row => scale x.1 x.2.1 x.2.2) := by
  unfold scale; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_crosses : R (fun x : Data × E × Album × Row × E => crosses x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold crosses; with_reducible_and_instances fun_prop

@[fun_prop] lemma r_meeting : R (fun x : Data × ℕ × Album × Ribbon => meeting x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold meeting; with_reducible_and_instances fun_prop


@[fun_prop] lemma re_Meeting :
    RE (fun x : Data × ℕ × Album × Ribbon => x.1.Meeting x.2.1 x.2.2.1 x.2.2.2) := by
  simp_rw [← meeting_iff]; with_reducible_and_instances fun_prop

/-! ## The certificate -/

def atlases (M : Data) (N : ℕ) (a : Album) : Prop :=
  AllLt (M.n+1) (fun i => AtlasN M N i (a.getD i []))

def primaries (M : Data) (N : ℕ) (a : Album) : Prop :=
  AllLt (M.n+1) (fun i => AllIn (a.getD i []) (fun p => Primary N M.g (pageSurface p)))

@[fun_prop] lemma re_atlases :
    RE (fun x : Data × ℕ × Album => atlases x.1 x.2.1 x.2.2) := by
  unfold atlases; with_reducible_and_instances fun_prop

@[fun_prop] lemma re_primaries :
    RE (fun x : Data × ℕ × Album => primaries x.1 x.2.1 x.2.2) := by
  unfold primaries; with_reducible_and_instances fun_prop

lemma allLt_iff (n p) : AllLt n p ↔ ∀ i : Fin n, p i.val := by
  simp only [AllLt,Fin.forall_iff]

lemma atlases_iff (M N a) : atlases M N a ↔ ∀ i, M.Atlas N i (M.leaf a i) := by
  simp only [atlases,allLt_iff,AtlasN,var_val,leaf]

lemma primaries_iff (M N a) :
    primaries M N a ↔ ∀ i, ∀ p ∈ M.leaf a i, Primary N M.g (pageSurface p) := by
  simp only [primaries,allLt_iff,AllIn,leaf]

@[fun_prop] theorem re_Valid :
    RE (fun x : Data × ℕ × Cert => x.1.Valid x.2.1 x.2.2) := by
  simp only [Valid,← atlases_iff,← primaries_iff]
  with_reducible_and_instances fun_prop

/-! ## Ledger -/

def accepted (x : ℕ × ℕ) : Prop := ∃ c, (modelAt x.1).Valid x.2 c

@[fun_prop] theorem re_accepted : RE accepted := by
  unfold accepted; with_reducible_and_instances fun_prop

theorem accepted_sound {a N} (h : accepted (a,N)) :
    ∃ T, Regional N T ∧ (modelAt a).Entry N T :=
  let ⟨_,hv⟩ := h
  hv.entry

theorem accepts {N T} (hn : 0 < N) (he : 2 ∣ N) (h : Regional N T) :
    ∃ a, accepted (a,N) ∧ (modelAt a).Entry N T := by
  obtain ⟨M,c,hv,hM⟩ := h.entry hn he
  obtain ⟨a,rfl⟩ := surjective_modelAt M
  exact ⟨a,⟨c,hv⟩,hM⟩

theorem nonempty_ledger : Nonempty Ledger := by
  refine ⟨accepted,re_accepted,?_,?_⟩
  · intro a N h
    obtain ⟨T,_,hT⟩ := accepted_sound h
    exact ⟨T,hT⟩
  · intro T
    obtain ⟨N,hn,he,h⟩ := exists_regional T
    obtain ⟨a,ha,hT⟩ := accepts hn he h
    exact ⟨a,N,ha,hT⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Read
