module

public import OAI.NumberTheory.Langlands.Fock.Floor.Window
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Window passive multiplication
-/

namespace OAI.NumberTheory.Langlands.Fock.Floor

open scoped Ac

variable {C D E B : Ac.{0}}

public lemma post_exact_bi [Abel C] [Abel D] [Abel E] [Abel B] {F : BiAF C D E} {G : AF E B}
    (h : F.Exact) (k : G.Exact) : (F.post G).Exact where
  left X := (h.left X).seq k
  right Y := (h.right Y).seq k

variable {V : Ac.{0}} {P : Grade → Ac.{0}}
    [Abel V] [QLinear V] [∀ u, Abel (P u)] [∀ u, QLinear (P u)]
    (w : Grade) (S : Scalars V) (μ : GrMul P)

/-- What we seek on the positive-positive sector. -/
private structure Both (u v : Grade) (f : BiAF (P u) (P v) (Loft w V P)) : Prop where
  exact : f.Exact
  fits {z} (p : PCut u v z) : Nonempty (BiAI f ((μ p).post (post w V P z)))
  pos {X Y} : ¬ IsZeroA (f X Y) → openP w (some u) ∧ openP w (some v) ∧ ∃ z, PCut u v z

omit [QLinear V] [∀ u, QLinear (P u)] in
private lemma both (e : ∀ {u v z} (p : PCut u v z), (μ p).Exact) (u v) :
    ∃ f, Both (V := V) w μ u v f := by
  by_cases h : ∃ z, PCut u v z
  · obtain ⟨z,p⟩ := h
    refine ⟨_, post_exact_bi (e p) (post_exact w V P z), ?_, ?_⟩
    · intro z' p'
      cases p.unique p'.toCut; exact ⟨.refl _⟩
    · intro X Y h
      have k := mark.live (P := payload V P) (h := openP w) (i := some z) h
      exact ⟨⟨p.fst, p.left.trans k.2⟩, ⟨p.snd, p.right.trans k.2⟩, _, p⟩
  · exact ⟨blankBi .., blankBi_exact .., fun p => (h ⟨_,p⟩).elim,
      fun k => (k (.zero _)).elim⟩

section

omit [Abel V] [QLinear V] in
public lemma at_left (m : BiAF C D E) (J : AF V C) (K : AF B D) (H : BiAF V B E)
    (e : BiAI (m.pre J K) H) (a : V) :
    Nonempty (AI (K.seq (m.left (J a))) (H.left a)) :=
  ⟨⟨e.app a, by
    intro X Y f
    change m.map (aid (J a)) (K.map f) ≫ₐ _ = _
    rw [← J.map_aid a]
    exact e.natural (aid a) f⟩⟩

omit [∀ u, Abel (P u)] in
private lemma erase (F : AF (Loft w V P) (Loft w V P))
    (u : IsoA (F (point w P S)) (point w P S))
    (h : ∀ i, Nonempty (AI ((post w V P i).seq F) (post w V P i))) :
    ∃ a : AI F (.id _), a.app (point w P S) = u := by
  let r (i) := (h i).some
  let j : ∀ x, IsoA (F (posts w P S x)) (posts w P S x)
    | none => u
    | some x => (r x.1).app x.2
  obtain ⟨a,e⟩ := (posts_basis w P S).lift F (.id _) j (by
    intro x y f hf
    cases hf with
    | unit =>
      erw [F.map_aid]
      change aid (F (posts w P S none)) ≫ₐ u.hom = u.hom ≫ₐ aid _
      erw [Mor.aid_seq, Mor.seq_aid]
    | pos h =>
      obtain ⟨k⟩ := h
      exact (r _).natural k)
  exact ⟨a, e none⟩

end

public lemma multiply (e : ∀ {u v z} (p : PCut u v z), (μ p).Exact) :
    ∃ m : BiAF (Loft w V P) (Loft w V P) (Loft w V P),
      m.Exact ∧ Nonempty (Shell μ m (post w V P)) ∧ Nonempty (Once m (point w P S)) := by
  choose f hf using both (V := V) w μ e
  let unit (v) := (S.act (payload V P v)).post (mark (payload V P) (openP w) v)
  have unit_ex (v) : (unit v).Exact := post_exact_bi (S.exact _) (mark.exact _)
  have unit_pos (v) (X Y) (h : ¬ IsZeroA (unit v X Y)) : openP w v := mark.live h
  let F : ∀ i j, BiAF (payload V P i) (payload V P j) (Loft w V P)
    | none, v => unit v
    | some u, none => (unit (some u)).flip
    | some u, some v => f u v
  obtain ⟨m,me,h⟩ := mark.glueBi (h := openP w) (k := openP w) F (by
      rintro (_ | u)
      · exact unit_ex
      rintro (_ | v)
      · exact (unit_ex (some u)).flip
      · exact (hf u v).exact)
    (by
      rintro (_ | u)
      · exact fun n => ⟨trivial, unit_pos _ _ _ n⟩
      rintro (_ | v)
      · exact fun n => ⟨unit_pos (some u) _ _ n, trivial⟩
      · exact fun n => ⟨((hf _ _).pos n).1, ((hf _ _).pos n).2.1⟩)
  let o := point w P S
  refine ⟨m,me,?_,?_⟩
  · refine ⟨⟨fun {u v z} p => (h (some u) (some v)).some.trans ((hf u v).fits p).some, ?_⟩⟩
    intro u v X Y l
    exact ((hf u v).pos (liveIso ((h (some u) (some v)).some.app X Y) l)).2.2
  let close (v) : AI ((unit v).left S.one) (mark _ _ v) := (S.erase _).post _
  let x : IsoA (m o o) o :=
    ((h none none).some.app S.one S.one).trans ((close none).app S.one)
  obtain ⟨l,hl⟩ := erase w S (m.left o) x (fun i => by
    obtain ⟨a⟩ := at_left m (loftV w V P) (post w V P i) (unit (some i))
      (h none (some i)).some S.one
    exact ⟨a.trans (close (some i))⟩)
  obtain ⟨r,hr⟩ := erase w S (m.right o) x (fun i => by
    obtain ⟨a⟩ := at_left m.flip (loftV w V P) (post w V P i) (unit (some i))
      (h (some i) none).some.flip S.one
    exact ⟨a.trans (close (some i))⟩)
  exact ⟨⟨l.app, r.app, l.natural, r.natural, hl.trans hr.symm⟩⟩

end OAI.NumberTheory.Langlands.Fock.Floor
