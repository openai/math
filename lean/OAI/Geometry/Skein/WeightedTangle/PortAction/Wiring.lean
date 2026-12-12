import OAI.CategoryTheory.DG.SubstitutionSystem

/-!
Finite wiring diagrams record how ports pass through a composite operation. Substitution, reversal
and erasure preserve the wiring laws.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function OAI.CategoryTheory.DG

variable {I J K : Type}

@[ext] structure PortShape where
  isStrand : Bool
  count : ℕ
  outgoing : ℕ → Bool
  strand_shape : isStrand = true → count = 1 ∧ outgoing = fun _ => false

namespace PortShape

def strand : PortShape := ⟨true, 1, fun _ => false, fun _ => ⟨rfl, rfl⟩⟩

def site (count : ℕ) (sail : ℕ → Bool) : PortShape :=
  ⟨false, count, sail, by simp⟩

variable {s : PortShape}

theorem strand_iff : s = strand ↔ s.isStrand = true := by
  constructor
  · rintro rfl; rfl
  · exact fun h => PortShape.ext h (s.strand_shape h).1 (s.strand_shape h).2

theorem site_ne_strand (count : ℕ) (sail : ℕ → Bool) : site count sail ≠ strand :=
  fun h => Bool.noConfusion (strand_iff.mp h)

def Pin (s : PortShape) (n : ℕ) (d : Bool) : Prop :=
  s ≠ strand ∧ n < s.count ∧ s.outgoing n = d

theorem Pin.unique {n d d'} (h : s.Pin n d) (k : s.Pin n d') : d = d' :=
  h.2.2.symm.trans k.2.2

def optionalPort (s : PortShape) (t : Option ℕ) (d : Bool) : Prop :=
  match t with | none => True | some n => s.Pin n d

def mirror (s : PortShape) : PortShape where
  isStrand := s.isStrand
  count := s.count
  outgoing n := if s.isStrand = false ∧ n < s.count then !s.outgoing n else s.outgoing n
  strand_shape h := by
    simpa [h] using s.strand_shape h

theorem mirror_strand : strand.mirror = strand := strand_iff.mpr rfl

theorem mirror_strand_iff : s.mirror = strand ↔ s = strand := by rw [strand_iff, strand_iff];rfl

theorem mirror_mirror (s : PortShape) : s.mirror.mirror = s := by
  refine PortShape.ext rfl rfl ?_
  funext n
  simp only [mirror]
  split <;> simp

theorem mirror_pin {n d} : s.mirror.Pin n d ↔ s.Pin n (!d) := by
  rw [Pin, Pin, ne_eq, mirror_strand_iff]
  refine and_congr_right fun h => and_congr_right fun hn => ?_
  have hs : s.isStrand = false := by simpa [strand_iff] using h
  change n < s.count at hn
  simp [mirror, hs, hn, Bool.not_eq_eq_eq_not]

theorem mirror_bit {t d} : s.mirror.optionalPort t d ↔ s.optionalPort t (!d) :=
  match t with | none => Iff.rfl | some _ => mirror_pin

end PortShape
open PortShape

@[ext] structure InputPort (I : Type) where
  slot : I
  num : ℕ

abbrev InputPort.Pin (x : I → PortShape) (a : InputPort I) (d : Bool) : Prop :=
  (x a.slot).Pin a.num d

def InputPort.map (f : I → J) (a : InputPort I) : InputPort J := ⟨f a.slot, a.num⟩

theorem InputPort.map_injective {f : I → J} (h : Injective f) : Injective (InputPort.map f) :=
  fun _ _ e => InputPort.ext (h (congrArg InputPort.slot e)) (congrArg (@InputPort.num J) e)

@[ext] structure Wiring (I : Type) where
  used : Set I
  root : ℕ → List (InputPort I)
  joinsInputs : Set (List (InputPort I))

namespace Wiring

variable {x : I → PortShape} {s : PortShape} {F : Wiring I}

def Line (F : Wiring I) (t : Option ℕ) (l : List (InputPort I)) : Prop :=
  match t with
  | none => l ∈ F.joinsInputs
  | some n => l = F.root n

theorem root_line (F : Wiring I) (n) : F.Line (some n) (F.root n) := rfl

theorem joinsInputs_line {l} (h : l ∈ F.joinsInputs) : F.Line none l := h

theorem line_ext {G : Wiring I} (u : F.used = G.used)
    (l : ∀ t l, F.Line t l ↔ G.Line t l) : F = G :=
  Wiring.ext u (funext fun n => (l _ _).mp (F.root_line n))
    (Set.ext fun _ => l none _)

def ValidPort (F : Wiring I) (x : I → PortShape) (a : InputPort I) : Prop :=
  a.slot ∈ F.used ∧ a.num < (x a.slot).count

def Before (x : I → PortShape) (a b : InputPort I) : Prop :=
  ¬a.Pin x false ∧ ¬b.Pin x true

structure Valid (x : I → PortShape) (s : PortShape) (F : Wiring I) : Prop where
  pure : s = strand → ∀ ⦃i⦄, i ∈ F.used → x i = strand
  past {n} : ¬n < s.count → F.root n = []
  validPort {t l} : F.Line t l → ∀ ⦃a⦄, a ∈ l → F.ValidPort x a
  locate {a} : F.ValidPort x a → ∃ t l, F.Line t l ∧ a ∈ l
  nodup {t l} : F.Line t l → l.Nodup
  only {t l} : F.Line t l → ∀ ⦃t' l'⦄, F.Line t' l' →
    ∀ ⦃a⦄, a ∈ l → a ∈ l' → t = t' ∧ l = l'
  order {t l} : F.Line t l → l.Pairwise (Before x)
  bit {t l} : F.Line t l → ∀ {d}, s.optionalPort t d ↔ ∃ a ∈ l, a.Pin x d

namespace Valid
variable (v : Valid x s F) {t : Option ℕ} {l : List (InputPort I)} {a b : InputPort I}
include v

theorem optionalPort_of_pin (e : F.Line t l) (h : a ∈ l) {d} (p : a.Pin x d) : s.optionalPort t d :=
  (v.bit e).mpr ⟨a, h, p⟩

theorem left (e : F.Line t l) (h : a ∈ l) (p : a.Pin x true) : ∃ l', l = a::l' := by
  obtain ⟨_|⟨b,u⟩,l',rfl⟩ := List.append_of_mem h
  · exact ⟨_, rfl⟩
  · exact ((v.order e).rel_of_mem_append List.mem_cons_self List.mem_cons_self |>.2 p).elim

theorem right (e : F.Line t l) (h : a ∈ l) (p : a.Pin x false) :
    ∃ l', l = l' ++ [a] := by
  obtain ⟨l', rest, rfl⟩ := List.append_of_mem h
  cases rest with
  | nil => exact ⟨_,rfl⟩
  | cons b u =>
    have q := (List.pairwise_append.mp (v.order e)).2.1
    exact (((List.pairwise_cons.mp q).1 b List.mem_cons_self).1 p).elim

theorem same (e : F.Line t l) (h : a ∈ l) {d} (p : a.Pin x d)
    (k : b ∈ l) (w : b.Pin x d) : a = b := by
  cases d
  · have q : l.reverse.head? = some a := by obtain ⟨_,rfl⟩ := v.right e h p; simp
    obtain ⟨_, rfl⟩ := v.right e k w
    simpa using q.symm
  · obtain ⟨_, rfl⟩ := v.left e h p
    obtain ⟨_, q⟩ := v.left e k w
    exact (List.cons.inj q).1

theorem joinsInputs_mem (h : l ∈ F.joinsInputs) : ∃ a, a ∈ l := by
  obtain ⟨a, ha, _⟩ := (v.bit (joinsInputs_line h) (d := true)).mp trivial
  exact ⟨a, ha⟩

theorem pure_joinsInputs (h : s = strand) : F.joinsInputs = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun l k => ?_
  obtain ⟨a, ha, p⟩ := (v.bit (joinsInputs_line k) (d := true)).mp trivial
  exact p.1 (v.pure h (v.validPort (joinsInputs_line k) ha).1)

theorem pure_inputPort (h : s = strand) : F.ValidPort x a ↔ a ∈ F.root 0 := by
  refine ⟨fun k => ?_, fun k => v.validPort (F.root_line 0) k⟩
  obtain ⟨t, l, e, z⟩ := v.locate k
  cases t with
  | none =>
    change l ∈ F.joinsInputs at e
    rw [v.pure_joinsInputs h] at e
    cases e
  | some n =>
    change l = _ at e
    subst l
    cases n with
    | zero => exact z
    | succ n =>
      rw [v.past (by rw [h]; exact Nat.not_lt.mpr (Nat.succ_pos n))] at z
      cases z

theorem strand_index_zero (e : F.Line t l) (h : a ∈ l) (p : x a.slot = strand) : a.num = 0 :=
  Nat.lt_one_iff.mp (by simpa [p, strand] using (v.validPort e h).2)

end Valid

def var (x : I → PortShape) (i : I) : Wiring I where
  used := {i}
  root n := if n < (x i).count then [⟨i, n⟩] else []
  joinsInputs := ∅

theorem valid_var (x : I → PortShape) (i : I) : Valid x (x i) (var x i) where
  pure h _ e := (mem_singleton_iff.mp e).symm ▸ h
  past h := ite_eq_right h
  validPort := by
    rintro (_|n) _ e
    · cases e
    cases e
    by_cases h : n < (x i).count <;> simp [var, h, ValidPort]
  locate := by
    rintro ⟨j, n⟩ ⟨u, c⟩
    obtain rfl : j = i := u
    exact ⟨_, _, root_line _ n, by simpa [var]⟩
  nodup := by
    rintro (_|n) _ e
    · cases e
    cases e
    by_cases h : n < (x i).count <;> simp [var, h]
  only := by
    rintro (_|n) _ e
    · cases e
    cases e
    rintro (_|m) _ e
    · cases e
    cases e
    by_cases h : n < (x i).count
    · by_cases k : m < (x i).count <;> simp [var, h, k]
    · simp [var, h]
  order := by
    rintro (_|n) _ e
    · cases e
    cases e
    by_cases h : n < (x i).count <;> simp [var, h]
  bit := by
    rintro (_|n) _ e
    · cases e
    cases e
    by_cases h : n < (x i).count <;> simp [var, h, optionalPort, InputPort.Pin, Pin]

def strands (l : List I) : Wiring I where
  used := {i | i ∈ l}
  root n := if n = 0 then l.map fun i => ⟨i, 0⟩ else []
  joinsInputs := ∅

theorem valid_strands (l : List I) (hn : l.Nodup) (h : ∀ i ∈ l, x i = strand) :
    Valid x strand (strands l) := by
  have tag : ∀ {t k}, (strands l).Line t k →
      ∀ ⦃a⦄, a ∈ k → t = some 0 ∧ (strands l).ValidPort x a := by
    rintro (_|n) _ e
    · cases e
    cases e
    cases n
    · intro a ha
      change a ∈ List.map _ l at ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact ⟨rfl, hi, by simp [h _ hi, strand]⟩
    · simp [strands]
  refine {
    pure := fun _ i => h i
    past := ?_
    validPort := fun e _ k => (tag e k).2
    locate := ?_
    nodup := ?_
    only := ?_
    order := ?_
    bit := ?_
  }
  · intro n k; cases n
    · exact (k (Nat.zero_lt_succ _)).elim
    · rfl
  · rintro ⟨i, n⟩ ⟨u, c⟩
    obtain rfl : n = 0 := by simpa [h i u,strand] using c
    exact ⟨_, _, root_line _ 0, List.mem_map.mpr ⟨i, u, rfl⟩⟩
  · rintro (_|n) _ e
    · cases e
    cases e
    cases n
    · exact hn.map (fun _ _ eq => congrArg InputPort.slot eq)
    · exact List.nodup_nil
  · intro t k e t' k' e' _ u u'
    obtain rfl := (tag e u).1
    obtain rfl := (tag e' u').1
    cases e; cases e'; exact ⟨rfl, rfl⟩
  · intro _ k e
    have z : k.Pairwise (fun _ _ => True) := List.pairwise_of_forall fun _ _ => trivial
    exact z.imp_of_mem fun ha hb _ =>
      ⟨fun p => p.1 (h _ (tag e ha).2.1), fun p => p.1 (h _ (tag e hb).2.1)⟩
  · rintro (_|n) _ e
    · cases e
    intro d
    exact iff_of_false (fun p => p.1 rfl)
      (by rintro ⟨a, u, p⟩; exact p.1 (h _ (tag e u).2.1))

def substitutedPort (f : I → Wiring J) (a : InputPort I) : List (InputPort J) :=
  (f a.slot).root a.num

def expand (f : I → Wiring J) (l : List (InputPort I)) : List (InputPort J) :=
  l.flatMap (substitutedPort f)

theorem substitutedPort_line (f : I → Wiring J) (a : InputPort I) :
    (f a.slot).Line (some a.num) (substitutedPort f a) := rfl

def sub (F : Wiring I) (f : I → Wiring J) : Wiring J where
  used := {j | ∃ i ∈ F.used, j ∈ (f i).used}
  root n := expand f (F.root n)
  joinsInputs := {l | (∃ k ∈ F.joinsInputs, expand f k = l) ∨ ∃ i ∈ F.used, l ∈ (f i).joinsInputs}

theorem line_expand (f : I → Wiring J) {t l} (h : F.Line t l) :
    (F.sub f).Line t (expand f l) := by
  cases t
  · exact Or.inl ⟨_, h, rfl⟩
  · cases h; rfl

theorem sub_line {f : I → Wiring J} {t l} :
    (F.sub f).Line t l ↔
      (∃ k, F.Line t k ∧ expand f k = l) ∨
      (t = none ∧ ∃ i ∈ F.used, l ∈ (f i).joinsInputs) := by
  cases t
  · rw [eq_self, true_and];rfl
  · simp [sub, Line, eq_comm]

theorem expand_assoc (l : List (InputPort I)) (f : I → Wiring J) (g : J → Wiring K) :
    expand g (expand f l) = expand (fun i => (f i).sub g) l := List.flatMap_assoc

theorem sub_sub (F : Wiring I) (f : I → Wiring J) (g : J → Wiring K) :
    (F.sub f).sub g = F.sub fun i => (f i).sub g := by
  refine Wiring.ext (Set.ext fun k => ?_) (funext fun n => expand_assoc _ _ _) (Set.ext fun l => ?_)
  · exact ⟨fun ⟨j, ⟨i, u, h⟩, k⟩ => ⟨i, u, j, h, k⟩, fun ⟨i, u, j, h, k⟩ => ⟨j, ⟨i, u, h⟩, k⟩⟩
  · constructor
    · rintro (⟨m,(⟨d,h,rfl⟩|⟨i,u,h⟩),rfl⟩|⟨j,⟨i,u,h⟩,k⟩)
      · exact Or.inl ⟨d, h, (expand_assoc d f g).symm⟩
      · exact Or.inr ⟨i, u, Or.inl ⟨_, h, rfl⟩⟩
      · exact Or.inr ⟨i, u, Or.inr ⟨j, h, k⟩⟩
    · rintro (⟨d,h,rfl⟩|⟨i,u,(⟨m,h,rfl⟩|⟨j,h,k⟩)⟩)
      · exact Or.inl ⟨expand f d, Or.inl ⟨_, h, rfl⟩, expand_assoc d f g⟩
      · exact Or.inl ⟨_, Or.inr ⟨i, u, h⟩, rfl⟩
      · exact Or.inr ⟨j, ⟨i, u, h⟩, k⟩

variable {y : J → PortShape} {f : I → Wiring J}

theorem var_sub {i : I} (h : Valid y (x i) (f i)) :
    (var x i).sub f = f i := by
  refine Wiring.ext (Set.ext fun j => ?_) (funext fun n => ?_) (Set.ext fun l => ?_)
  · simp [sub, var]
  · by_cases n' : n < (x i).count
    · simp [sub, var, n', expand, substitutedPort]
    · simp [sub, var, n', expand, h.past n']
  · simp [sub, var]

theorem Valid.sub_vars (v : Valid x s F) : F.sub (var x) = F := by
  have e {t l} (h : F.Line t l) : expand (var x) l = l :=
    (List.flatMap_congr (g := fun a => [a]) fun a k =>
      ite_eq_left (v.validPort h k).2).trans (by simp)
  refine Wiring.ext (Set.ext fun i => ?_) (funext fun n => e (root_line _ n))
    (Set.ext fun l => ?_)
  · simp [sub, var]
  · constructor
    · rintro (⟨d,h,rfl⟩|⟨i,u,h⟩)
      · rwa [e (joinsInputs_line h)]
      · cases h
    · exact fun h => Or.inl ⟨_, h, e (joinsInputs_line h)⟩

theorem Valid.sub_congr (v : Valid x s F) {g : I → Wiring J}
    (h : ∀ i ∈ F.used, f i = g i) : F.sub f = F.sub g := by
  have e {t l} (k : F.Line t l) : expand f l = expand g l :=
    List.flatMap_congr fun _ ha => by rw [substitutedPort,substitutedPort,h _ (v.validPort k ha).1]
  refine Wiring.ext (Set.ext fun _ => ?_) (funext fun n => e (root_line _ n))
    (Set.ext fun l => ?_)
  · simp only [sub, Set.mem_ofPred]
    exact exists_congr fun i => and_congr_right fun u => by rw [h i u]
  · simp only [sub, Set.mem_ofPred]
    exact or_congr (exists_congr fun k => and_congr_right fun u => by rw [e (joinsInputs_line u)])
      (exists_congr fun i => and_congr_right fun u => by rw [h i u])

namespace Valid

section
variable (v : Valid x s F) (vf : ∀ i ∈ F.used, Valid y (x i) (f i))
  (h : DisjointSupports fun i => (f i).used)
include vf h

theorem substitutedPort_only {a a' : InputPort I} (u : a.slot ∈ F.used) (u' : a'.slot ∈ F.used)
    {b} (p : b ∈ substitutedPort f a) (q : b ∈ substitutedPort f a') : a = a' := by
  have e :=
    h ((vf _ u).validPort (substitutedPort_line f a) p).1 ((vf _ u').validPort
        (substitutedPort_line f a') q).1
  rcases a with ⟨i, n⟩; rcases a' with ⟨j, m⟩
  change i = j at e
  subst j

  cases ((vf i u).only (root_line _ n) (root_line _ m) p q).1
  rfl

include v

theorem expand_not_extra {t l i l' b} (k : F.Line t l) (p : b ∈ expand f l)
    (u : i ∈ F.used) (e : l' ∈ (f i).joinsInputs) (q : b ∈ l') : False := by
  obtain ⟨a, ha, p⟩ := List.mem_flatMap.mp p
  obtain rfl := h ((vf _ (v.validPort k ha).1).validPort (substitutedPort_line f a) p).1
    ((vf i u).validPort (joinsInputs_line e) q).1
  cases ((vf _ u).only (substitutedPort_line f a) (joinsInputs_line e) p q).1

theorem sub_partial : Valid y s (F.sub f) where
  pure e _ p := by
    obtain ⟨i, u, p⟩ := p
    exact (vf i u).pure (v.pure e u) p
  past n := by rw [Wiring.sub]; simp [v.past n,expand]
  validPort := by
    intro t l e b p
    rcases sub_line.mp e with ⟨_,k,rfl⟩|⟨_,i,u,k⟩
    · obtain ⟨a, ha, p⟩ := List.mem_flatMap.mp p
      have u := (v.validPort k ha).1
      obtain ⟨z, c⟩ := (vf _ u).validPort (substitutedPort_line f a) p
      exact ⟨⟨_, u, z⟩, c⟩
    · obtain ⟨z, c⟩ := (vf i u).validPort (joinsInputs_line k) p
      exact ⟨⟨i, u, z⟩, c⟩
  locate := by
    rintro b ⟨⟨i, u, z⟩, c⟩
    obtain ⟨t, l, e, p⟩ := (vf i u).locate (a := b) ⟨z, c⟩
    cases t with
    | none => exact ⟨_,_,sub_line.mpr (Or.inr ⟨rfl,i,u,e⟩),p⟩
    | some n =>
      cases e
      have k : n < (x i).count := by
        by_contra h'
        rw [(vf i u).past h'] at p
        cases p
      obtain ⟨_, _, e, ha⟩ := v.locate (a := ⟨i, n⟩) ⟨u, k⟩
      exact ⟨_, _, line_expand f e, List.mem_flatMap.mpr ⟨_, ha, p⟩⟩
  nodup := by
    intro t l e
    rcases sub_line.mp e with ⟨_,k,rfl⟩|⟨_,i,u,k⟩
    · exact List.pairwise_flatMap.mpr
        ⟨fun a ha => (vf _ (v.validPort k ha).1).nodup (substitutedPort_line f a),
          List.Pairwise.imp_of_mem (fun ha hb n _ p _ q eq => n (substitutedPort_only vf h
            (v.validPort k ha).1 (v.validPort k hb).1 (eq ▸ p) q)) (v.nodup k)⟩
    · exact (vf i u).nodup (joinsInputs_line k)
  only := by
    intro t l e t' l' e' b p q
    rcases sub_line.mp e with ⟨_,k,rfl⟩|⟨rfl,i,u,k⟩ <;>
      rcases sub_line.mp e' with ⟨_,k',rfl⟩|⟨rfl,j,u',k'⟩
    · obtain ⟨a, ha, p⟩ := List.mem_flatMap.mp p
      obtain ⟨a', ha', q⟩ := List.mem_flatMap.mp q
      obtain rfl := substitutedPort_only vf h (v.validPort k ha).1 (v.validPort k' ha').1 p q
      obtain ⟨rfl, rfl⟩ := v.only k k' ha ha'
      exact ⟨rfl, rfl⟩
    · exact (v.expand_not_extra vf h k p u' k' q).elim
    · exact (v.expand_not_extra vf h k' q u k p).elim
    · obtain rfl :=
        h ((vf i u).validPort (joinsInputs_line k) p).1 ((vf j u').validPort
            (joinsInputs_line k') q).1
      exact (vf i u).only (joinsInputs_line k) (joinsInputs_line k') p q
  order := by
    intro t l e
    rcases sub_line.mp e with ⟨_,k,rfl⟩|⟨_,i,u,k⟩
    · exact List.pairwise_flatMap.mpr
        ⟨fun a ha => (vf _ (v.validPort k ha).1).order (substitutedPort_line f a),
          (v.order k).imp_of_mem fun {a a'} ha ha' g _ p _ q =>
            ⟨fun z => g.1 ((vf _ (v.validPort k ha).1).optionalPort_of_pin (substitutedPort_line f a) p z),
              fun z => g.2 ((vf _ (v.validPort k ha').1).optionalPort_of_pin (substitutedPort_line f a') q z)⟩⟩
    · exact (vf i u).order (joinsInputs_line k)
  bit := by
    intro t l e d
    rcases sub_line.mp e with ⟨_,k,rfl⟩|⟨rfl,i,u,k⟩
    · rw [v.bit k]
      constructor
      · rintro ⟨a, ha, z⟩
        obtain ⟨b, p, w⟩ :=
          ((vf _ (v.validPort k ha).1).bit (substitutedPort_line f a) (d := d)).mp z
        exact ⟨b, List.mem_flatMap.mpr ⟨a, ha, p⟩, w⟩
      · rintro ⟨b, p, z⟩
        obtain ⟨a, ha, p⟩ := List.mem_flatMap.mp p
        exact ⟨a, ha, (vf _ (v.validPort k ha).1).optionalPort_of_pin (substitutedPort_line f a) p z⟩
    · exact (vf i u).bit (joinsInputs_line k)

end

theorem sub (v : Valid x s F) (vf : ∀ i, Valid y (x i) (f i))
    (h : DisjointSupports fun i => (f i).used) : Valid y s (F.sub f) :=
  v.sub_partial (fun i _ => vf i) h

end Valid

def map (r : I → J) (F : Wiring I) : Wiring J where
  used := r '' F.used
  root n := (F.root n).map (InputPort.map r)
  joinsInputs := List.map (InputPort.map r) '' F.joinsInputs

variable {r : I → J}

theorem map_line {t l} :
    (F.map r).Line t l ↔ ∃ k, F.Line t k ∧ k.map (InputPort.map r) = l := by
  cases t
  · rfl
  · simp [map, Line, eq_comm]

theorem line_map (r : I → J) {t l} (h : F.Line t l) :
    (F.map r).Line t (l.map (InputPort.map r)) :=
  map_line.mpr ⟨l, h, rfl⟩

theorem map_injective (h : Injective r) : Injective (map r) := by
  have k : Injective (List.map (InputPort.map r)) :=
    List.map_injective_iff.mpr (InputPort.map_injective h)
  exact fun _ _ e => Wiring.ext
    (image_injective.mpr h (congrArg Wiring.used e))
    (funext fun n => k (congrFun (congrArg Wiring.root e) n))
    (image_injective.mpr k (congrArg Wiring.joinsInputs e))

theorem Valid.sub_map (v : Valid (fun i => y (r i)) s F) :
    (F.sub fun i => var y (r i)) = F.map r := by
  have e {t l} (k : F.Line t l) :
      expand (fun i => var y (r i)) l = l.map (InputPort.map r) :=
    (List.flatMap_congr (g := fun a => [InputPort.map r a]) fun a ha =>
      ite_eq_left (v.validPort k ha).2).trans (by clear k; induction l <;> simp [*])
  refine Wiring.ext (Set.ext fun j => ?_) (funext fun n => e (root_line _ n))
    (Set.ext fun l => ?_)
  · simp [Wiring.sub, var, map, eq_comm]
  · constructor
    · rintro (⟨k,h,rfl⟩|⟨i,_,h⟩)
      · exact ⟨k, h, (e (joinsInputs_line h)).symm⟩
      · cases h
    · rintro ⟨k, h, rfl⟩
      exact Or.inl ⟨k, h, e (joinsInputs_line h)⟩

theorem Valid.focus {G : Wiring J} (v : Valid y s G) (h : G.used ⊆ range r) :
    ∃ F, Valid (fun i => y (r i)) s F ∧ F.map r = G := by
  classical
  let x := fun i => y (r i)
  let g (j : J) := if u : j ∈ G.used then var x (h u).choose else strands []
  have route {j i} (k : i ∈ (g j).used) : r i = j := by
    unfold g at k
    split at k
    · next u =>
        obtain rfl : i = _ := mem_singleton_iff.mp k
        exact (h u).choose_spec
    · cases k
  have w : Valid x s (G.sub g) :=
    v.sub_partial (fun j u => by
      rw [show g j = _ from dite_eq_left u]
      simpa only [x, (h u).choose_spec] using valid_var x (h u).choose)
      (fun _ _ _ k l => (route k).symm.trans (route l))
  refine ⟨_, w, ?_⟩
  rw [← Valid.sub_map (r := r) (y := y) w, sub_sub]
  refine (v.sub_congr ?_).trans v.sub_vars
  intro j u
  rw [show g j = _ from dite_eq_left u,
    var_sub (show Valid y (x _) _ from valid_var y (r (h u).choose)), (h u).choose_spec]

def mirror (F : Wiring I) : Wiring I where
  used := F.used
  root n := (F.root n).reverse
  joinsInputs := List.reverse '' F.joinsInputs

theorem mirror_line {t l} :
    F.mirror.Line t l ↔ ∃ k, F.Line t k ∧ k.reverse = l := by
  cases t
  · rfl
  · simp [Wiring.mirror, Line, eq_comm]

theorem line_reverse {t l} (h : F.Line t l) : F.mirror.Line t l.reverse :=
  mirror_line.mpr ⟨_, h, rfl⟩

theorem mirror_mirror (F : Wiring I) : F.mirror.mirror = F := by
  refine Wiring.ext rfl (funext fun _ => List.reverse_reverse _) ?_
  simp [Wiring.mirror, ← image_comp]

theorem mirror_var (x : I → PortShape) (i : I) :
    (var x i).mirror = var (fun j => (x j).mirror) i := by
  refine Wiring.ext rfl (funext fun n => ?_) (image_empty _)
  by_cases h : n < (x i).count <;> simp [Wiring.mirror, var, PortShape.mirror, h]

theorem reverse_expand (f : I → Wiring J) (l : List (InputPort I)) :
    (expand f l).reverse = expand (fun i => (f i).mirror) l.reverse :=
  List.reverse_flatMap

theorem mirror_sub (F : Wiring I) (f : I → Wiring J) :
    (F.sub f).mirror = F.mirror.sub (fun i => (f i).mirror) := by
  refine Wiring.ext rfl (funext fun _ => reverse_expand _ _) (Set.ext fun l => ?_)
  constructor
  · rintro ⟨_,(⟨k,h,rfl⟩|⟨i,u,h⟩),rfl⟩
    · exact Or.inl ⟨_, ⟨_, h, rfl⟩, (reverse_expand f k).symm⟩
    · exact Or.inr ⟨i, u, _, h, rfl⟩

  · rintro (⟨_,⟨k,h,rfl⟩,rfl⟩|⟨i,u,_,h,rfl⟩)
    · exact ⟨_, Or.inl ⟨k, h, rfl⟩, reverse_expand f k⟩
    · exact ⟨_, Or.inr ⟨i, u, h⟩, rfl⟩

theorem Valid.mirror (v : Valid x s F) :
    Valid (fun i => (x i).mirror) s.mirror F.mirror where
  pure e _ u := mirror_strand_iff.mpr (v.pure (mirror_strand_iff.mp e) u)
  past n := by simp [Wiring.mirror,v.past n]
  validPort e _ p := by
    obtain ⟨_, k, rfl⟩ := mirror_line.mp e
    exact v.validPort k (List.mem_reverse.mp p)
  locate h := by
    obtain ⟨_, _, e, p⟩ := v.locate h
    exact ⟨_, _, line_reverse e, List.mem_reverse.mpr p⟩
  nodup e := by
    obtain ⟨_, k, rfl⟩ := mirror_line.mp e
    simpa using v.nodup k
  only e _ _ e' _ p q := by
    obtain ⟨_, k, rfl⟩ := mirror_line.mp e
    obtain ⟨_, k', rfl⟩ := mirror_line.mp e'
    obtain ⟨rfl, rfl⟩ := v.only k k' (List.mem_reverse.mp p) (List.mem_reverse.mp q)
    exact ⟨rfl, rfl⟩
  order e := by
    obtain ⟨_, k, rfl⟩ := mirror_line.mp e
    exact List.pairwise_reverse.mpr ((v.order k).imp fun h =>
      ⟨fun p => h.2 (mirror_pin.mp p), fun p => h.1 (mirror_pin.mp p)⟩)
  bit e := by
    obtain ⟨_, k, rfl⟩ := mirror_line.mp e
    simp [mirror_bit, v.bit k, InputPort.Pin, mirror_pin]

end Wiring

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function OAI.CategoryTheory.DG

variable {I J K : Type}

open PortShape

namespace Wiring
open scoped Classical

variable {x : I → PortShape} {y : J → PortShape} {s : PortShape}
  {F G : Wiring I} {f : I → Wiring J}

def empty : Wiring I := ⟨∅, fun _ => [],∅⟩

theorem blank_valid (x : I → PortShape) : Valid x strand empty := by
  have e : empty = strands (I := I) [] := by
    simp [empty, strands]
  rw [e]
  exact valid_strands [] List.nodup_nil (by simp)

theorem blank_sub (f : I → Wiring J) : empty.sub f = empty := by
  simp [empty, sub, expand]

theorem Valid.eq_blank (v : Valid x s F) (h : F.used = ∅) : F = empty := by
  have z {t l} (e : F.Line t l) {a} (p : a ∈ l) : False := by
    have q := (v.validPort e p).1
    rw [h] at q
    cases q
  refine Wiring.ext h (funext fun n => ?_) (Set.eq_empty_iff_forall_notMem.mpr fun l k =>
    z (joinsInputs_line k) (v.joinsInputs_mem k).choose_spec)
  by_contra w
  exact z (root_line F n) (List.exists_mem_of_ne_nil _ w).choose_spec

def nonStrandVar (x : I → PortShape) (i : I) : Wiring I :=
  if x i = strand then empty else var x i

def erase (x : I → PortShape) (F : Wiring I) := F.sub (nonStrandVar x)

theorem used_nonStrandVar {i j} : j ∈ (nonStrandVar x i).used ↔ j = i ∧ x i ≠ strand := by
  by_cases h : x i = strand <;> simp [nonStrandVar, h, empty, var]

theorem valid_nonStrandVar (x : I → PortShape) (i : I) : Valid x (x i) (nonStrandVar x i) := by
  unfold nonStrandVar
  split
  · next h => rw [h]; exact blank_valid x
  · exact valid_var x i

theorem used_erase {i} : i ∈ (F.erase x).used ↔ i ∈ F.used ∧ x i ≠ strand := by
  simp [erase, sub, used_nonStrandVar]

theorem Valid.erase (v : Valid x s F) : Valid x s (F.erase x) :=
  v.sub (valid_nonStrandVar x) (fun _ _ _ h k =>
    (used_nonStrandVar.mp h).1.symm.trans (used_nonStrandVar.mp k).1)

theorem Valid.erase_blank (v : Valid x s F) (h : s = strand) : F.erase x = empty :=
  v.erase.eq_blank (Set.eq_empty_iff_forall_notMem.mpr fun _ k =>
    (used_erase.mp k).2 (v.pure h (used_erase.mp k).1))

theorem Valid.erase_id (v : Valid x s F) (h : ∀ i ∈ F.used, x i ≠ strand) : F.erase x = F :=
  (v.sub_congr fun i u => ite_eq_right (h i u)).trans v.sub_vars

theorem erase_var (x : I → PortShape) (i : I) : (var x i).erase x = nonStrandVar x i :=
  var_sub (valid_nonStrandVar x i)

theorem erase_sub (F : Wiring I) (vf : ∀ i, Valid y (x i) (f i)) :
    (F.sub f).erase y = (F.erase x).sub (fun i => (f i).erase y) := by
  rw [erase, sub_sub, erase, sub_sub]
  refine congrArg F.sub (funext fun i => ?_)
  change (f i).erase y = (nonStrandVar x i).sub _
  unfold nonStrandVar
  split
  · next h => rw [blank_sub, (vf i).erase_blank h]
  · exact (var_sub (f := fun i => (f i).erase y) (vf i).erase).symm

theorem Valid.erase_map {r : I → J} (v : Valid (fun i => y (r i)) s F) :
    (F.map r).erase y = (F.erase (fun i => y (r i))).map r := by
  rw [← v.sub_map, erase_sub _ (x := fun i => y (r i)) (fun i => valid_var y (r i)),
    ← v.erase.sub_map]
  exact v.erase.sub_congr fun i u => (erase_var _ _).trans (ite_eq_right (used_erase.mp u).2)

theorem line_erase (x : I → PortShape) {t l} (h : F.Line t l) :
    (F.erase x).Line t (expand (nonStrandVar x) l) :=
  line_expand (nonStrandVar x) h

theorem pin_expand {a : InputPort I} {d} (p : a.Pin x d) {l} (h : a ∈ l) :
    a ∈ expand (nonStrandVar x) l :=
  List.mem_flatMap.mpr ⟨a, h, by simp [substitutedPort, nonStrandVar, p.1, var, p.2.1]⟩

end Wiring

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
