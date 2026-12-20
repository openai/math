module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.AlbumDefs
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.CollageTask
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Focus
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Padding
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor
import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Table
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.LinkTen

/-!
# Producing an album

Each quadrature index gets a unary frame, using scalability to
realize the index weight exactly (accounting for the program
coefficient). Fees are uniform over the indices because the V
spot has fixed variance.

Pick any natural collage on these islands. The resulting pixels
are lit: we get shots for every configuration simultaneously.
For this we can retag and tensor along the decomposition provided
by the collage, because the lighting-up is at anchors on display.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR Cfg
open scoped Quaternion

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Strict] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples} {g : Prog s Ω} {t : Telescope g.geo} {C : Type} [Fintype C]

namespace Album
variable (lens : Lens ext N)

def flashHere {g : SiteGeo Ω} (t : Telescope g) (d : Ctx t.gazer.P) (c : Cfg G κ) : d.I → Cfg G κ :=
  flash (d.incl.anc t.v) (d.incl.anc t.h) c

structure Live (a : Album G F L Φ g t) : Prop where
  good : a.Good ext N
  weighs (i) : (a.c i).Weighs (t.gazer.cov 0 (a.q.pt i))
  shot (i c) : lens.Shot (a.c i).toDesk (flashHere t (a.c i) c)
    (a.e i) (a.f i) ((a.r i).obj c) ((a.r i).pack c)

theorem live [s.RankLaw] [s.AtomLaw] [s.PPRank]
    (g : Prog s Ω) (t : Telescope g.geo) (k : ℕ) :
    ∃ a : Album G F L Φ g t, Live lens a ∧ a.q.Mesh (1 / (k + 1 : ℝ)) := by
  choose δ hd hd' using fun ω =>
    (t.gazer.cov_legal t.gazer.zero_mem_dom ω).scalable s
  obtain ⟨q,hq,hq'⟩ := Quad.exists_quad Ω (fun ω => δ ω * g.Cf.rk) k
  specialize hq' (fun ω => mul_pos (hd ω) g.pos)
  choose d wd len_d using fun i => hd' (q.pt i) (q.wt i / g.Cf.rk)
    (div_pos (q.pos i) g.pos) ((div_lt_iff₀ g.pos).mpr (hq' i))
  choose e f r hb hH hV hready hs using fun i =>
    lens.unary (d i).toDesk (wd i).pos ((d i).incl.anc t.v) ((d i).incl.anc t.h)
  refine ⟨⟨q,d,e,f,r⟩, ⟨?_, wd, hs⟩, hq⟩
  refine ⟨?_, fun i c => lens.form (hs i c), fun i c => lens.neutral (hs i c),
    hb, hH, hV, ?_⟩
  · intro i
    change (e i).src.rk * g.Cf.rk = _
    rw [← (lens.table (hs i 0)).len_core, len_d, div_mul_cancel₀ _ g.pos.ne']
  · intro x
    refine ⟨lens.fee (t.first.new.X.mat t.first.anchor t.first.anchor) x, fun i => ?_⟩
    rw [← t.v_diag (q.pt i), ← (wd i).seen, Desk.seen, HMat.mat_select,
      QMat.mul_adj_select_apply, QMat.select_mul_apply]
    exact hready i x

variable {lens} {a : Album G F L Φ g t}

theorem Live.islands (h : Live lens a) : a.islands.Good where
  weighs := h.weighs
  table i := lens.table (h.shot i 0)

omit [UPTheory] in section

variable {g₀ : SiteGeo Ω} {t₀ : Telescope g₀} {d : Ctx (t₀.pins C)}

theorem glow_one [Subsingleton C] (k : C) {d₀ : Ctx t₀.gazer.P}
    (c : C → Cfg G κ) (f : d₀.I ↪ d.I)
    (hf : ∀ u, f (d₀.incl.anc u) = d.incl.anc (k,u)) :
    (fun i => glow d c (f i)) = flashHere t₀ d₀ (c k) := by
  funext i
  by_cases hi : i ∈ Set.range d₀.incl.anc
  · obtain ⟨u,rfl⟩ := hi
    rw [hf, Telescope.glow_at, flashHere, flash, flash]
    classical
    rw [← apply_ite (d₀.incl.anc : _ → _)]
    simp only [d₀.incl.anc.injective.eq_iff]
  · have hi' : f i ∉ Set.range d.incl.anc := by
      rintro ⟨⟨j,u⟩, he⟩
      rw [Subsingleton.elim j k, ← hf] at he
      exact hi ⟨_, f.injective he⟩
    rw [Telescope.glow_off _ _ _ hi', flashHere, flash, ite_eq_right]
    rw [← apply_ite (d₀.incl.anc : _ → _)]
    exact fun he => hi ⟨_,he.symm⟩

variable {C₁ C₂ : Type} [Fintype C₁] [Fintype C₂]
    {d₁ : Ctx (t₀.pins C₁)} {d₂ : Ctx (t₀.pins C₂)}

theorem glow_side (c : C → Cfg G κ)
    (l : C₁ → C) (r : C₂ → C)
    (cov : ∀ i, i ∈ Set.range l ∨ i ∈ Set.range r)
    (l' : d₁.I ↪ d.I) (r' : d₂.I ↪ d.I)
    (hl : ∀ i u, l' (d₁.incl.anc (i,u)) = d.incl.anc (l i,u))
    (hr : ∀ i u, r' (d₂.incl.anc (i,u)) = d.incl.anc (r i,u))
    (disj : ∀ i j, l' i ≠ r' j) :
    (fun i => glow d c (l' i)) = glow d₁ (c ∘ l) := by
  funext i
  by_cases hi : i ∈ Set.range d₁.incl.anc
  · obtain ⟨⟨j,u⟩,rfl⟩ := hi
    rw [hl, Telescope.glow_at, Telescope.glow_at]
    rfl
  · have hi' : l' i ∉ Set.range d.incl.anc := by
      rintro ⟨⟨j,u⟩, he⟩
      rcases cov j with ⟨k,rfl⟩|⟨k,rfl⟩
      · rw [← hl] at he
        exact hi ⟨_,l'.injective he⟩
      · rw [← hr] at he
        exact disj _ _ he.symm
    rw [Telescope.glow_off _ _ _ hi, Telescope.glow_off _ _ _ hi']

end

theorem Live.of_built (h : Live lens a) {j : C → a.q.I} {d : Ctx (t.pins C)} {f}
    (hb : a.islands.Built j d f) (c : C → Cfg G κ) :
    lens.Shot d.toDesk (glow d c) (Finset.univ.ten (a.e ∘ j)) f
      (Finset.univ.ten fun i => (a.r (j i)).obj (c i))
      (Finset.univ.ten fun i => (a.r (j i)).pack (c i)) := by
  refine Islands.Built.rec (A := a.islands)
    (motive := fun {C} _ j d f _ => ∀ c : C → Cfg G κ,
      lens.Shot d.toDesk (glow (t := t) d c) (Finset.univ.ten (a.e ∘ j)) f
        (Finset.univ.ten fun i => (a.r (j i)).obj (c i))
        (Finset.univ.ten fun i => (a.r (j i)).pack (c i))) ?_ ?_ hb c
  · intro C _ _ j k d e he c
    rw [Finset.ten_univ_unique _ k, Finset.ten_univ_unique _ k,
      Finset.ten_univ_unique _ k]
    apply lens.retag e
    rw [glow_one (d₀ := a.c (j k)) k c e.anc
      (fun u => congrArg (fun p => p.anc u) he)]
    exact h.shot (j k) (c k)
  · intro C C₁ C₂ _ _ _ j d₁ d₂ f₁ f₂ d e he _ _ add h₁ h₂ ih₁ ih₂ c
    let l := fun i : C₁ => e (.inl i)
    let r := fun i : C₂ => e (.inr i)
    have cov (i : C) : i ∈ Set.range l ∨ i ∈ Set.range r := by
      obtain ⟨k|k,rfl⟩ := e.surjective i
      · exact .inl ⟨k,rfl⟩
      · exact .inr ⟨k,rfl⟩
    have hl (i u) : add.left.anc (d₁.incl.anc (i,u)) = d.incl.anc (l i,u) :=
      congrArg (fun p => p.anc (i,u)) h₁
    have hr (i u) : add.right.anc (d₂.incl.anc (i,u)) = d.incl.anc (r i,u) :=
      congrArg (fun p => p.anc (i,u)) h₂
    rw [he.ten, he.ten, he.ten]
    apply lens.mul add
    · rw [glow_side c l r cov _ _ hl hr add.anc.disj]
      exact ih₁ (c ∘ l)
    · rw [glow_side c r l (fun i => (cov i).symm) _ _ hr hl
        (fun i j => (add.anc.disj j i).symm)]
      exact ih₂ (c ∘ r)

theorem Live.prints (h : Live lens a) {col : Collage a.islands} (hn : col.Natural) :
    a.Prints lens col where
  nat := hn
  lit {C} _ _ j :=
    { weighs := by rw [Geo.cov_allWord]; exact hn.weighs j
      glow := h.of_built (hn.built j) }
  mass {C} _ _ j := by
    change (Finset.univ.ten (a.e ∘ j)).src.rk * g.wt C = _
    have hw : g.wt C = ∏ _ : C, g.Cf.rk := by
      rw [g.wt_eq, Nat.card_eq_fintype_card, Finset.prod_const, Finset.card_univ]
    rw [Map.Link.src_ten, s.rk_ten, hw, ← Finset.prod_mul_distrib, Quad.pi_wt]
    exact Finset.prod_congr rfl fun i _ => h.good.weight (j i)

end Album

public theorem Lens.album [HasCollages]
    [s.RankLaw] [s.AtomLaw] [s.PPLaw] [s.PPRank] (lens : Lens ext N)
    (g : Prog s Ω) (t : Telescope g.geo) (k : ℕ) :
    ∃ a : Album G F L Φ g t,
      a.q.Mesh (1 / (k + 1 : ℝ)) ∧ a.Good ext N ∧ ∃ col, a.Prints lens col := by
  obtain ⟨a,h,hm⟩ := Album.live lens g t k
  obtain ⟨col,hn⟩ := HasCollages.exists_collage h.islands
  exact ⟨a,hm,h.good,col,h.prints hn⟩

end OAI.NumberTheory.BSD.RADCOM.C10
