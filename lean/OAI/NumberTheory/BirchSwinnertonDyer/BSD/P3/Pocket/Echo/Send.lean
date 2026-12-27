module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Glue

/-!
Adding vertices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m s s' : Finset ℝ} {z w : Tile Y} {i : ℝ}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}
variable {x y : a.E s}

variable {θ : ℝ} {t : ℝ → ℝ} {u : Tuple a s}

variable {v : Tuple a s'}

lemma Heard.off (p : ¬ A.U ⊆ s) : Heard a k s o A t x y :=
  fun _ hz => (p hz.packed).elim

lemma Sends.refl (k : Dial Y) (u : Tuple a s) : Sends a k Finset.Subset.rfl u u where
  out _ _ _ := by rw [Vox.via_refl]
  via _ p _ _ _ := .off p

lemma Sends.like {e : s ⊆ s'} {w} (uv : Sends a k e u v)
    (hw : ∀ A t, Heard a k s' false A t (w A) (v A)) : Sends a k e u w where
  out A p t := (hw A t).trans (uv.out A p t)
  via A p _ t d := (hw A t).trans (uv.via A p _ t d)

variable (g : k.Good f) (q : k.Show s)
include g q

variable (e : s ⊆ s') (ws : s' ⊆ Y.V)
include ws

include e in
lemma donor (ok : Eligible k s' A t) (ins : ¬ A.U ⊆ s) :
    ∃ B, Driver s A B (Y.ρ / 2) t := by
  obtain ⟨B, _, p⟩ := greedy_donor g e q.ne ws ok ins
  exact ⟨B, p _ (.refl Y.box_pos)⟩

open CategoryTheory.Limits
variable [limits : HasLimitsOfSize.{0,0} C] [exactLim : AB5StarOfSize.{0,0} C]
  [pres : PreservesLimitsOfSize.{0,0} (FM.embedding C)]
omit limits exactLim pres

include limits exactLim pres in
/-- Solve the face addition equations by pasting. -/
lemma Compatible.sends (c : Compatible a k s u) : ∃ v, Sends a k e u v := by
  have one (A : Pack Y) :
      ∃ x, (A.U ⊆ s → ∀ t, Heard a k s' false A t x (a.via e (u A))) ∧
           (¬ A.U ⊆ s → ∀ B t, Driver s A B (Y.ρ / 2) t →
             Heard a k s' false A t x (a.via e (u B))) := by
    by_cases p : A.U ⊆ s
    · exact ⟨_, fun _ _ => .refl _, fun n => (n p).elim⟩
    by_cases p' : A.U ⊆ s'
    · obtain ⟨x, h⟩ := paste (o := false) (A := A) g
        (fun B => Driver s A B (Y.ρ / 2)) (fun B => a.via e (u B))
        (fun _ => driver_open e p')
        (fun _ hz _ ft => donor g q e ws (hz.eligible g ft) p)
        (fun _ _ _ d d' => consequence g q e ws (d.high g) (d'.high g) (c _) (c _))
      exact ⟨x, fun n => (p n).elim, fun _ => h⟩
    · exact ⟨0, fun n => (p n).elim, fun _ _ _ _ => .off p'⟩
  choose v h using one
  exact ⟨v, fun A => (h A).1, fun A => (h A).2⟩

variable {e}
namespace Sends

/-- Output readings on adding vertices are determined (even full-depth). -/
lemma unique {w} (uv : Sends a k e u v) (uw : Sends a k e u w)
    (A : Pack Y) (t : ℝ → ℝ) : Heard a k s' false A t (v A) (w A) := by
  by_cases p : A.U ⊆ s
  · exact (uv.out A p t).trans (uw.out A p t).symm
  apply Heard.at_eligible g; intro ok
  obtain ⟨B, d⟩ := donor g q e ws ok p
  exact (uv.via A p B t d).trans (uw.via A p B t d).symm

/-- Output compatibility. -/
lemma compat (uv : Sends a k e u v) (c : Compatible a k s u) :
    Compatible a k s' v := by
  have q' := q.mono e ws
  intro A B t r
  apply Heard.at_eligible g; intro ok
  obtain ⟨sub, root, -⟩ := trigger_scene g ok r
  have b := r.now g ok
  by_cases p : A.U ⊆ s
  · -- Both outside. Use old overlap compatibility.
    have pb := sub.trans p
    refine (uv.out A p t).loosen.trans ?_
    refine ((c A B t (r.face e pb)).out g q e p).trans ?_
    exact ((uv.out B pb t).symm.strict_here g q' b).loosen
  by_cases pb : B.U ⊆ s
  · -- Mixed. Both B and a greedy choice on s send to A; use consequence there.
    obtain ⟨D, price, pay⟩ := greedy_donor g e q.ne ws ok p
    have d := pay t (.refl Y.box_pos)
    refine (uv.via A p D t d).loosen.trans ?_
    have agree := consequence g q e ws
      (show Qualified k s A D _ t from ⟨d.lower g, price (pb root)⟩)
      ⟨b.toDriver.face e pb, b.price⟩ (c D) (c B)
    exact (agree.trans ((uv.out B pb t).symm.strict_here g q' b)).loosen
  · -- Both packed. A donor to B is valid also for A.
    obtain ⟨D, d⟩ := donor g q e ws (b.eligible g) pb
    have da := d.trans b.toDriver
    exact ((uv.via A p D t da).trans
      ((uv.via B pb D t d).symm.strict_here g q' b)).loosen

variable {s'' : Finset ℝ} {j : s' ⊆ s''} {v' : Tuple a s''}

omit ws in
/-- Adding in two steps gives the same readings. -/
lemma trans (wss : s'' ⊆ Y.V) (uv : Sends a k e u v) (vv : Sends a k j v v')
    (c : Compatible a k s u) :
    Sends a k (e.trans j) u v' := by
  have ws := j.trans wss
  have q' := q.mono e ws
  constructor
  · intro A pa t
    rw [← a.via_via e j]
    exact (vv.out A (pa.trans e) t).trans ((uv.out A pa t).out g q' j (pa.trans e))
  intro A p B t b
  by_cases pa : A.U ⊆ s'
  · rw [← a.via_via e j]
    exact (vv.out A pa t).trans ((uv.via A p B t b).out g q' j pa)
  apply Heard.at_eligible g; intro ok
  obtain ⟨D, d⟩ := donor g q' j wss ok pa
  refine (vv.via A pa D t d).trans ?_
  -- Route D via the initial face.
  have route : ∃ E, Driver s A E (Y.ρ / 2) t ∧
      Heard a k s' false D t (v D) (a.via e (u E)) := by
    by_cases pd : D.U ⊆ s
    · exact ⟨D, d.face e pd, uv.out D pd t⟩
    · obtain ⟨E, r⟩ := donor g q e ws ((d.high g).eligible g) pd
      exact ⟨E, r.trans d, uv.via D pd E t r⟩
  obtain ⟨E, r, h⟩ := route
  refine (h.strict g q' j wss (d.high g)).trans ?_
  rw [a.via_via]
  exact consequence g q _ wss (r.high g) (b.high g) (c E) (c B)

omit q ws in
/-- Outside addition is restriction on readings. -/
lemma outside (uv : Sends a k e u v) (p : A.U ⊆ s) :
    v A - a.via e (u A) ∈ blank a k s' false A :=
  heard_blank g (uv.out A p)

/-- Output readings determined by input readings, even using assigned depths
(statement about zero readings — apply also to differences). -/
lemma descends (uv : Sends a k e u v) (hu : ∀ A, u A ∈ blank a k s false A)
    (A : Pack Y) : v A ∈ blank a k s' false A := by
  by_cases p : A.U ⊆ s
  · rw [← sub_add_cancel (v A) (a.via e (u A))]
    exact add_mem (uv.outside g p) (blank_via g q e p (hu A))
  apply mem_blank.mpr; intro z hz
  apply strict_cut g q e ws hz
  intro t ft
  obtain ⟨B, _, pay⟩ := greedy_donor g e q.ne ws (hz.eligible g ft) p
  exact ⟨B, u B, hu B, fun t' n =>
    ⟨((pay t' n).high g).strict g, uv.via A p B t' (pay t' n) z hz⟩⟩

end Sends

omit ws

/-!
### Representation and transition
-/

include limits exactLim pres

/-- Extend root tuple to an entire solution. -/
lemma represented (c : Compatible a k s u) :
    ∃ v ∈ solution a k s, v s = u := by
  choose! v h using (fun s' e w => Compatible.sends g q (s' := s') e w c)
  let v' : Band a := Function.update v s u
  have eq : v' s = u := Function.update_self ..
  have h' (s' : Finset ℝ) (e : s ⊆ s') (w : s' ⊆ Y.V) : Sends a k e u (v' s') := by
    by_cases r : s' = s
    · subst s'; rw [eq]; exact .refl ..
    · unfold v'; rw [Function.update_of_ne r]; exact h _ _ w
  refine ⟨v', mem_solution.mpr ?_, eq⟩
  constructor
  · intro _ e w
    exact (h' _ e w).compat g q w c
  intro t t' e j w
  have q' := q.mono e (j.trans w)
  have uv := h' t e (j.trans w)
  obtain ⟨_, b⟩ := (uv.compat g q (j.trans w) c).sends g q' j w
  exact b.like ((h' t' (e.trans j) w).unique g q w (uv.trans g q w b c))

/-- Realize a cell kernel element by a solution with prior entries zero. -/
lemma realize (hx : x ∈ blank a k s true A) :
    ∃ v ∈ solution a k s, x - v s A ∈ blank a k s false A ∧ ∀ B < A, v s B = 0 := by
  obtain ⟨u, c, p, r⟩ := compatible_piece g q hx
  obtain ⟨v, hv, eq⟩ := represented g q c
  refine ⟨v, hv, ?_, ?_⟩
  · rw [eq]; exact p
  · rw [eq]; exact r

omit g q limits exactLim pres

lemma Heard.att (le : k ≤ k') (h : Heard a k' s o A t x y) :
    Heard a k s o A t x y :=
  fun z hz => h z (hz.mono le)

/-- Keep the same ambient representatives when weakening tests. -/
lemma solution_mono (le : k ≤ k') : solution a k' s ≤ solution a k s := by
  intro v hv
  have h := mem_solution.mp hv
  apply mem_solution.mpr
  constructor
  · intro t e w A B t' r
    exact (h.good t e w A B t'
      ⟨r.packed, r.prior, ((Dial.wider le A).h).trans_lt r.score⟩).att le
  · intro t t' e j w
    have p := h.sends t t' e j w
    exact ⟨fun A i t => (p.out A i t).att le,
      fun A i B t d => (p.via A i B t d).att le⟩

end Echo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
