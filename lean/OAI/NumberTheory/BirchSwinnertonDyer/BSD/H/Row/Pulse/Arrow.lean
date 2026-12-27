module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Depth


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat Filter Topology
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}

namespace Pulse

structure Pen (r : Pulse m) (I : Type) where
  {A : Shape J}
  {B : Shape J}
  F : Col m A
  G : Col m B
  x : I → Mat A B K
  ok : r.Sound F G x

/-- Common tensor of a (localized) arrow X → Y. -/
def Pen.Arrow (X Y : Pen r I) (f : I → Mat Y.A X.B K) : Prop :=
  r.Sound Y.F X.G f ∧ ∃ a b,
    Y.F.Bdd X.F a ∧ Y.G.Bdd X.G b ∧
    (∀ i, a ◆ X.x i = f i) ∧ (∀ i, Y.x i ◆ b = f i)

def Pen.diag (X Y : Pen r I) : Pen r I :=
  ⟨_, _, _, X.ok.bidi Y.ok⟩

/-- Data for the old residual calculation. -/
structure Deal (r : Pulse m) where
  {A : Shape J}
  {B : Shape J}
  {C : Shape J}
  {D : Shape J}
  F : Col m A
  G : Col m B
  N : Col m C
  L : Col m D
  x : Mat A B K
  b : Mat C B K
  c : Mat A D K
  v : ℝ
  hx : r.FiniteBid F G x
  hb : r.FiniteBid N G b
  hc : r.FiniteBid F L c
  limit : Tendsto (fun s => r.oldResidual F G N L x (m.cash s • b) (m.cash s • c))
    atTop (𝓝 v)

namespace Deal

variable (z : Deal r) (t : r.Tune I)

def load (X Y : Pen r I) (f : I → Mat Y.A X.B K) : ℝ :=
  t.depth (z.F.prod Y.F) (z.G.prod X.G) (z.N.prod X.F) (z.L.prod Y.G)
    (fun i => z.x ⍟ f i) (fun i => z.b ⍟ X.x i) (fun i => z.c ⍟ Y.x i)

theorem load_id (X : Pen r I) :
    z.load t X X X.x = z.v * t.price X.F X.G X.x := by
  refine tendsto_nhds_unique
    (t.tendsto_depth (z.hx.cross X.ok) (z.hb.cross X.ok) (z.hc.cross X.ok))
    ((z.limit.mul_const _).congr ?_)
  intro s
  rw [← t.residual_cross z.hx (z.hb.cash _) (z.hc.cash _) X.ok]
  simp only [Tune.step, smul_kron]; rfl

variable {X Y X' Y' : Pen r I} {f : I → Mat Y.A X.B K} {f' : I → Mat Y'.A X'.B K}

theorem compress (hf : r.Sound Y.F X.G f)
    {p q u v}
    (hp : Y'.F.Free Y.F p) (hq : X.G.Free X'.G q)
    (hu : X.F.Bdd X'.F u) (hv : Y'.G.Bdd Y.G v)
    (h : ∀ i, X.x i ◆ q = u ◆ X'.x i) (g : ∀ i, p ◆ Y.x i = Y'.x i ◆ v)
    (e : ∀ i, p ◆ f i ◆ q = f' i) :
    z.load t X' Y' f' ≤ z.load t X Y f := by
  exact t.depth_compress (z.hx.cross hf) (z.hb.cross X.ok) (z.hc.cross Y.ok)
    (z.hb.cross X'.ok) (z.hc.cross Y'.ok)
    (z.F.free_one.kron hp) (z.G.free_one.kron hq) (hu.after _) (hv.after _)
    (by simp [kron_mm,h]) (by simp [kron_mm,g]) (by simp [kron_mm,e])

/-- Replacing both constraints; for the second comparison only need
one-sided inverses, still localized. -/
theorem iso (hf : X.Arrow Y f)
    {u v} (hu : X.F.Bdd Y.F u) (hv : X.G.Bdd Y.G v)
    (h : ∀ i, X.x i = u ◆ f i)
    (g : ∀ i, Y.x i = f i ◆ v) :
    z.load t X Y f = z.v * t.price Y.F X.G f := by
  obtain ⟨hs, a, b, ha, hb, h₁, h₂⟩ := hf
  let Z : r.Pen I := ⟨_, _, _, hs⟩
  refine Eq.trans ?_ (z.load_id t Z)
  exact le_antisymm
    (z.compress t Z.ok Y.F.free_one X.G.free_one ha hb
      (by simpa [Z] using fun i => (h₁ i).symm)
      (by simpa [Z] using fun i => (h₂ i).symm) (by simp [Z]))
    (z.compress t hs Y.F.free_one X.G.free_one hu hv
      (by simpa [Z]) (by simpa [Z]) (by simp [Z]))

theorem nilpotent {f : I → Mat X.A X.B K} (hf : r.Sound X.F X.G f)
    {a b} (ha : X.F.Bdd X.F a) (hb : X.G.Bdd X.G b)
    (h₁ : ∀ i, a ◆ X.x i = f i) (h₂ : ∀ i, X.x i ◆ b = f i)
    (aa : a ◆ a = 0) (bb : b ◆ b = 0) :
    z.load t X X f = z.v * t.price X.F X.G f := by
  have k : Tendsto (fun s => z.load t X X (f + m.cash s • X.x))
      atBot (𝓝 (z.load t X X f)) := by
    refine (t.depth_tendsto (z.hx.cross hf) (z.hx.cross X.ok)
      (z.hb.cross X.ok) (z.hc.cross X.ok)).congr ?_
    intro s; simp only [load, Pi.add_apply, Pi.smul_apply, kron_add, kron_smul]; rfl
  refine tendsto_nhds_unique ?_ ((t.price_tendsto hf X.ok).const_mul _)
  apply k.congr
  intro s
  obtain ⟨_,hu,_,hua⟩ := ha.inverse aa s
  obtain ⟨_,hv,hbv,_⟩ := hb.inverse bb s
  have p i : (a + m.cash s • 1) ◆ X.x i = (f + m.cash s • X.x) i := by simp [h₁]
  have q i : X.x i ◆ (b + m.cash s • 1) = (f + m.cash s • X.x) i := by simp [h₂]
  exact z.iso t
    ⟨hf.add (X.ok.cash _), _, _,
      ha.add (X.F.free_one.bdd.smul (m.pays_cash _)),
      hb.add (X.G.free_one.bdd.smul (m.pays_cash _)), p, q⟩ hu hv
    (fun i => by rw [← p, ← mm_assoc, hua, one_mm])
    (fun i => by rw [← q, mm_assoc, hbv, mm_one])

/-- External product rule. -/
theorem arrow (hf : X.Arrow Y f) :
    z.load t X Y f = z.v * t.price Y.F X.G f := by
  obtain ⟨hs, a, b, ha, hb, h₁, h₂⟩ := hf
  let Z := X.diag Y
  let g (i) : Mat Z.A Z.B K := inr _ _ _ ◆ f i ◆ fst _ _ _
  have hi := X.F.free_inr Y.F
  have hp := X.G.free_fst Y.G
  have hj := X.F.free_snd Y.F
  have hq := X.G.free_inl Y.G
  have hjq i : snd _ _ _ ◆ g i ◆ inl _ _ _ = f i := by simp [g, Z, Pen.diag]
  have hg : r.Sound Z.F Z.G g := (hs.right hp).left hi
  rw [show t.price Y.F X.G f = t.price Z.F Z.G g from
    le_antisymm (t.budget hg hj hq hjq) (t.mono hs hi hp)]
  have k : z.load t X Y f = z.load t Z Z g := le_antisymm
    (z.compress t hg hj hq (X.F.free_inl _).bdd (X.G.free_snd _).bdd
      (by simp [Z, Pen.diag]) (by simp [Z, Pen.diag]) hjq)
    (z.compress t hs hi hp (X.F.free_fst _).bdd (X.G.free_inr _).bdd
      (by simp [Z, Pen.diag]) (by simp [Z, Pen.diag]) (fun _ => rfl))
  rw [k]
  refine z.nilpotent t hg (ha.wrap hi (X.F.free_fst _)) (hb.wrap (X.G.free_inr _) hp)
    ?_ ?_ (by simp [Z, Pen.diag]) (by simp [Z, Pen.diag])
  · simp [g, Z, Pen.diag, ← h₁]
  · simp [g, Z, Pen.diag, ← h₂]

end Deal
end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
