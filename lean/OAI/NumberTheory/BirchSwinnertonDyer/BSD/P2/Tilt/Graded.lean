module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt.Window

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt

open Score SharedCat Filter Topology

/-- Interpolation/min expressions. Normal form for the cone. -/
inductive Form (α : Type*) where
  | atom (i : α) (r : ℝ)
  | const (c : ℝ)
  | op (o : Op) (x y : Form α)

variable {α : Type*} {L : LL}

/-- Evaluation with a common tilt added to every leaf (including constants). -/
def Form.eval (v : α → B L) (u : B L) : Form α → B L
  | .atom i r => u + (v i).scale r
  | .const c => u + (0 : B L).shift c
  | .op o x y => o (x.eval v u) (y.eval v u)


def normal : Term α → ℝ → Form α
  | .atom i, r => .atom i r
  | .const c, r => .const (r*c)
  | .inf x y, r => .op .min (normal x r) (normal y r)
  | .add x y, r => .op .mid (normal x (2*r)) (normal y (2*r))
  | .shift x c, r => .op .mid (normal x (2*r)) (.const (2*r*c))
  | .scale x c, r => if 0 < c then normal x (r*c) else .const 0

namespace Form

variable (v : α → B L)

lemma atom_eq (i r) : (atom i r).eval v 0 = (v i).scale r :=
  B.ext (zero_add _)

lemma const_eq (c) : (const c).eval v 0 = (0 : B L).shift c :=
  B.ext (zero_add _)

lemma scales (s : Score L) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (s.scale c).scale r = s.scale (r*c) := by
  apply Score.ext
  intro t
  rw [level_scale _ hr, level_scale _ hc, level_scale _ (mul_pos hr hc)]
  congr 1
  ring

lemma normal_eq (x : Term α) {r : ℝ} (hr : 0 < r) :
    ((normal x r).eval v 0).val = (x.eval (fun i => (v i).val)).scale r := by
  induction x generalizing r with
  | atom => rw [normal, atom_eq]; rfl
  | const => simp [normal, const_eq, scale_const hr.le]
  | inf x y hx hy =>
    rw [normal, eval, Term.eval, scale_inf, ← hx hr, ← hy hr]
    rfl
  | scale x c hx =>
    rw [normal, Term.eval]
    split_ifs with h
    · rw [hx (mul_pos hr h), scales _ hr h]

    · simp [const_eq, scale_of_nonpos _ (le_of_not_gt h)]
  | add x y hx hy =>
    have d : 0 < 2*r := by positivity
    rw [normal, eval, Op.middle, Term.eval, scale_add, hx d, hy d,
      scales _ (by norm_num) d, scales _ (by norm_num) d,
      show 1/2 * (2*r) = r by ring]
  | shift x c hx =>
    have d : 0 < 2*r := by positivity
    rw [normal, eval, Op.middle, Term.eval, ← add_const, scale_add, hx d, const_eq,
      B.val_shift, B.val_zero, zero_shift, ← scale_const d.le,
      scales _ (by norm_num) d, scales _ (by norm_num) d,
      show 1/2 * (2*r) = r by ring]

lemma normal_one (x : Term α) :
    ((normal x 1).eval v 0).val = x.eval (fun i => (v i).val) := by
  rw [normal_eq v x zero_lt_one, scale_one]


lemma readable {β : Type*} {w : β → Score L} {u : B L}
    (hv : ∀ i, Readable w (v i).val) (hu : Readable w u.val)
    (x : Form α) : Readable w (x.eval v u).val := by
  induction x with
  | atom i r => exact hu.add ((hv i).scale r)
  | const c => exact hu.add ((Readable.zero w).shift c)
  | op o _ _ hx hy =>
    cases o
    · exact hx.inf hy
    · exact (hx.scale _).add (hy.scale _)

lemma normal_meet (u : B L) (A : Finset (Term α)) (h : A.Nonempty) (t) :
    ((normal (meet A) 1).eval v u).val.level t =
      A.inf fun a => ((normal a 1).eval v u).val.level t :=
  combine_inf Term.inf id (.const 0) A h (fun a => ((normal a 1).eval v u).val.level t)
    (fun _ _ => rfl)

end Form

variable {Z : B L} {a : ℝ}

namespace Mesh

variable (G : Mesh Z a) (v : α → B L)

def eval (x : Form α) : B G.All := x.eval (G.D ∘ v) 0

lemma eval_atom (i r) : G.eval v (.atom i r) = G.D ((v i).scale r) := by
  rw [eval, Form.atom_eq]
  exact B.ext (map_scale _ _ G.isMap_cut _).symm

lemma eval_const (c) : G.eval v (.const c) = G.D ((0 : B L).shift c) := by
  rw [eval, Form.const_eq, G.D.shift, G.zero]

def heated (r : ℝ) (x : Form α) := x.eval (G.D ∘ v) (G.D (Z.scale r))
end Mesh

def Leaf : Form α → Prop
| .atom .. | .const .. => True
| .op .. => False

namespace Leaf

variable {x : Form α} (h : Leaf x) (v : α → B L)
include h

lemma eval (u) : x.eval v u = u + x.eval v 0 := by
  cases x
  · rw [Form.atom_eq]; rfl
  · rw [Form.const_eq]; rfl
  · cases h

variable (G : Mesh Z a)

lemma graded : G.eval v x = G.D (x.eval v 0) := by
  cases x
  · rw [Mesh.eval_atom, Form.atom_eq]
  · rw [Mesh.eval_const, Form.const_eq]
  · cases h

lemma hotter (r) : G.heated v r x = G.plus r (G.eval v x) :=
  h.eval _ _

lemma heated (r) : G.heated v r x = G.D (x.eval v (Z.scale r)) := by
  rw [h.hotter,h.graded,h.eval v (Z.scale r), G.add]
  rfl
end Leaf

lemma casesLeaf {P : Form α → Prop} (base : ∀ x, Leaf x → P x)
    (op : ∀ o x y, P x → P y → P (.op o x y)) (x) : P x := by
  induction x with
  | atom => exact base _ trivial
  | const => exact base _ trivial
  | op o x y hx hy => exact op o x y hx hy

lemma near (Z : B L) (a) (v : α → B L) (x : Form α) :
    ∃ c, 0 ≤ c ∧ (∀ u, Near (x.eval v u) u c) ∧
      (∀ G : Mesh Z a, Near (G.eval v x) 0 c) ∧
      ∀ G : Mesh Z a, ∀ r, Near (G.heated v r x) (G.D (Z.scale r)) c := by
  induction x using casesLeaf with
  | base x h =>
    obtain ⟨c,hc,b⟩ := Near.zero (x.eval v 0)
    have e (u) : Near (x.eval v u) u c := by
      rw [h.eval]
      simpa [Action.plus] using (Action.plus u).near b
    exact ⟨c,hc,e,fun G => by rw [h.graded, ← G.zero]; exact G.D.near b,
      fun G _ => by rw [h.heated]; exact G.D.near (e _)⟩
  | op o _ _ hx hy =>
    obtain ⟨c,hc,h,u,r⟩ := hx
    obtain ⟨d,_,k,w,s⟩ := hy
    have l := le_max_left c d
    have m := le_max_right c d
    exact ⟨_,hc.trans l,
      fun _ => o.near ((h _).mono l) ((k _).mono m),
      fun _ => o.near ((u _).mono l) ((w _).mono m),
      fun _ _ => o.near ((r ..).mono l) ((s ..).mono m)⟩


namespace Scheme

variable (S : Scheme Z a) (v : α → B L)

/-- Asymptotic compatibility with refinement, uniformly from j to k ≥ j
as j goes to infinity (sequential test). -/
def Travels (x : Form α) : Prop :=
  ∀ j k : ℕ → ℕ, Tendsto j atTop atTop → (h : j ≤ k) →
    Close atTop
      (fun i => (S.refine (h i)).arrow ((S.G (j i)).eval v x))
      (fun i => (S.G (k i)).eval v x)

variable {S v} in
lemma both {x y : Form α} (hx : S.Travels v x) (hy : S.Travels v y) :
    ∃ d, Tendsto (fun i => dist ((S.G i).eval v x) ((S.G i).eval v y)) atTop (𝓝 d) := by
  obtain ⟨b,hb,_,u,_⟩ := near Z a v x
  obtain ⟨c,hc,_,w,_⟩ := near Z a v y
  apply converges (c:=(b+c)*√L.mass)
  · refine fun i => ⟨dist_nonneg,?_⟩
    simpa only [Mesh.mass] using ((u (S.G i)).trans (w _).symm).bound (add_nonneg hb hc)
  · exact fun _ _ t h => less _ (hx _ _ t h) (hy _ _ t h)

theorem travels (x : Form α) : S.Travels v x := by
  induction x using casesLeaf with
  | base x h =>
    exact fun _ _ _ _ => .of_eq fun i => by
      rw [h.graded,h.graded,Mesh.Refinement.arrow_D]
  | op o x y hx hy =>
    intro j k t h
    obtain ⟨d,lim⟩ := both hx hy

    obtain ⟨b,hb,_,u,_⟩ := near Z a v x
    obtain ⟨c,hc,_,w,_⟩ := near Z a v y
    exact passes _ o (fun _ => Mesh.mass _)
      ⟨_, add_nonneg hb hc, fun _ => (u _).trans (w _).symm⟩
      (hx _ _ t h) (hy _ _ t h) (lim.comp t) (lim.comp (tendsto_atTop_mono h t))

theorem converges (x y : Form α) :
    ∃ d, Tendsto (fun i => dist ((S.G i).eval v x) ((S.G i).eval v y)) atTop (𝓝 d) :=
  both (S.travels _ _) (S.travels _ _)
end Scheme

namespace Coarse

variable {S : Scheme Z a} {p : Speed S} (q : Coarse p) (v : α → B L)
abbrev C (k) := S.G (q.j k)

theorem coarseComparison (x : Form α) :
    Close atTop (fun k => (q.C k).D (x.eval v (Z.scale (p.r k))))
      (fun k => (q.C k).heated v (p.r k) x) := by
  induction x using casesLeaf with
  | base x h => exact .of_eq fun k => (h.heated ..).symm
  | op o x y hx hy =>
    obtain ⟨b,hb,u,_⟩ := near Z a v x
    obtain ⟨c,hc,w,_⟩ := near Z a v y
    exact (commutes_loss o _ (fun _ => rfl)
      ⟨_, add_nonneg hb hc, fun _ => (u _).trans (w _).symm⟩
      (q.loss _ _ _ _ (fun _ => u _) (fun _ => w _))).trans (hx.op o hy)

/-- Commutation up to vanishing error for each of the three arrows. -/
theorem arrows (x : Form α) :
    Close atTop (fun k => (q.C k).plus (p.r k) ((q.C k).eval v x))
      (fun k => (q.C k).heated v (p.r k) x) ∧
    Close atTop (fun k => (S.refine (q.le k)).arrow ((q.C k).heated v (p.r k) x))
      (fun k => (S.G k).heated v (p.r k) x) ∧
    Close atTop (fun k => (S.G k).shift (-p.r k) ((S.G k).heated v (p.r k) x))
      (fun k => (S.G k).eval v x) := by
  induction x using casesLeaf with
  | base x h =>
    refine ⟨.of_eq (fun k => (h.hotter ..).symm), .of_eq (fun k => ?_), ?_⟩
    · rw [h.heated,h.heated,Mesh.Refinement.arrow_D]
    · simp_rw [h.hotter]
      exact p.fine_leaf _
  | op o x y hx hy =>
    obtain ⟨d,h₃⟩ := S.converges v x y
    have h₀ := h₃.comp q.tends
    have a₁ := less _ hx.1 hy.1
    have a₂ := less _ hx.2.1 hy.2.1
    have a₃ := less _ hx.2.2 hy.2.2
    have h₁ := a₁.squeeze (a₂.trans a₃) h₀ h₃
    have h₂ := a₂.squeeze a₃ h₁ h₃
    obtain ⟨b,hb,_,u,u'⟩ := near Z a v x
    obtain ⟨c,hc,_,w,w'⟩ := near Z a v y
    have nn := add_nonneg hb hc
    exact ⟨passes _ o (fun _ => Mesh.mass _) ⟨_, nn, fun _ => (u _).trans (w _).symm⟩
        hx.1 hy.1 h₀ h₁,
      passes _ o (fun _ => Mesh.mass _) ⟨_, nn, fun _ => (u' ..).trans (w' ..).symm⟩
        hx.2.1 hy.2.1 h₁ h₂,
      passes _ o (fun _ => Mesh.mass _) ⟨_, nn, fun _ => (u' ..).trans (w' ..).symm⟩
        hx.2.2 hy.2.2 h₂ h₃⟩
end Coarse

namespace Speed
variable {S : Scheme Z a} (p : Speed S) (v : α → B L)

theorem comparison (x : Form α) :
    Close atTop
      (fun k => (S.G k).D (x.eval v (Z.scale (p.r k))))
      (fun k => (S.G k).shift (p.r k) ((S.G k).eval v x)) := by
  obtain ⟨q⟩ := p.coarse
  obtain ⟨_,t,u⟩ := q.arrows v x
  have e := ((q.coarseComparison v x).map _).trans t
  simp only [Mesh.Refinement.arrow_D] at e
  have f := (e.map _).trans u
  simpa only [Mesh.shift_shift] using f.map (fun k => (S.G k).shift (p.r k))

theorem separates (s) (x : Form α) :
    Tendsto (fun k =>
      integral (half (p.r k*a) s) (x.eval v (Z.scale (p.r k))).val (Z.scale (p.r k)).val -
      (S.G k).sideTrace s ((S.G k).eval v x)) atTop (𝓝 0) := by
  obtain ⟨c,hc,_,hy,_⟩ := near Z a v x
  exact p.separate _ (p.comparison v x) hc (fun _ => hy _) s
end Speed

namespace Mesh

/-- Trace in the sum on one side, computed per piece. -/
def w (G : Mesh Z a) (s : Bool) (v : α → Score L) (x : Term α) : ℝ :=
  ∑ i with G.side i = s, (x.eval (fun j => (v j).grade (G.P i) (G.Q i))).trace

lemma w_eq (G : Mesh Z a) (s : Bool) (v : α → B L) (x : Term α) :
    G.w s (fun i => (v i).val) x = G.sideTrace s (G.eval v (normal x 1)) := by
  unfold w sideTrace eval
  rw [Form.normal_one]
  simp only [Bundle.part_term, Function.comp_apply, part]
end Mesh

namespace Scheme

open Joint
variable {ι : Type*} (S : Scheme Z a)
variable {β : Type*} (v : α → B L) (src : β → Score L)

lemma tilted
    (hsrc : EntropyLaw src) (hz : Readable src Z.val)
    (hv : ∀ i, Readable src (v i).val)
    (R : ℝ) (s : Set ℝ) :
    Balanced fun A : Finset (Term α) =>
      integral s ((normal (meet A) 1).eval v (Z.scale R)).val (Z.scale R).val := by
  refine balanced_integral src hsrc (fun e => ((normal e 1).eval v (Z.scale R)).val) ?_
    _ (fun _ => B.b _) (Form.normal_meet v _) _ (B.b _)
  intro e t
  exact ((Form.readable v hv (u:=Z.scale R) (hz.scale R) (normal e 1)).level t).isSensor

theorem graded
    (hsrc : EntropyLaw src) (hz : Readable src Z.val)
    (v : α → Score L) (hv : ∀ i, Readable src (v i)) (bv : ∀ i, (v i).Bounded)
    (s : Bool)
    {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
    (w : α → Score K) (bw : ∀ i, (w i).Bounded)
    {F : Filter ι} [F.NeBot] {k : ι → ℕ} (t : Tendsto k F atTop)
    (lim : ∀ x : Term α,
      Tendsto (fun i => (S.G (k i)).w s v x) F (𝓝 (x.eval w).trace)) :
    EntropyLaw w := by
  let v' (i) : B L := ⟨v i,bv i⟩
  apply recover _ _ bw
  obtain ⟨p⟩ := speed S
  refine Balanced.limit (F:=F)
    (fun i => tilted v' src hsrc hz hv (p.r (k i)) (half (p.r (k i)*a) s)) ?_
  intro A _
  have h := p.separates v' s (normal (meet A) 1)
  simp_rw [← Mesh.w_eq] at h
  simpa [Tilt.w, Function.comp_def, v'] using (h.comp t).add (lim (meet A))

end Scheme
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt
