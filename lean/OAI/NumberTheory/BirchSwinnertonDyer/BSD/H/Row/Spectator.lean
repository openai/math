module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stems

/-!
# Spectator evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat Flat
open scoped Classical ENNReal

variable {P I J K : Type} [Fintype I] [Field K] {A B C D : Shape J}

def tray (x : I → Mat A B K) : Mat (A * gray I) B K :=
  fun j => Matrix.of fun a b => x a.2 j a.1 b

theorem tray_right (x : I → Mat A B K) (b : Mat B D K) :
    tray (fun i => x i ◆ b) = tray x ◆ b := rfl

theorem tray_left (a : Mat C A K) (x : I → Mat A B K) :
    tray (fun i => a ◆ x i) = (a ⍟ 1) ◆ tray x := by
  ext j ⟨c,i⟩ b
  simp [mm_apply,Matrix.mul_apply,tray,Matrix.one_apply]
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun p : A j × (gray I : Shape J) j =>
    if i = p.2 then a j c p.1 * x p.2 j p.1 b else 0)).symm
  simp

namespace Market

theorem w_reindex (n : Market J P K)
    {F : Deck P A} {H : Deck P C} (G : Deck P B) {d s}
    (e : Reindex A C) (he : F.Inlay H (fun j => e j))
    (x : Mat A B K) (y : Mat C B K) (hy : ∀ j a b, y j (e j a) b = x j a b) :
    n.w d s H G y = n.w d s F G x := by
  have eq : y = graph K (fun j => e j) ◆ x := by
    ext j c b
    obtain ⟨a,rfl⟩ := (e j).surjective c
    rw [mm_apply,hy, graph_mul_apply _ (e j).injective]
  rw [eq,w,w,Deck.cost_inlay_left n.p he]

variable (n : Market J P K)
  (S : Deck P (gray I : Shape J)) (d : ℝ)
  (F : Deck P A) (G : Deck P B) (H : Deck P C) (L : Deck P D)

def taste (x : I → Mat A B K) := n.w d 0 (F.prod S) G (tray x)

variable {n S d F G H L}

theorem taste_mono (h : n.Plain S) (hd : 0 < d) {a : Mat C A K} {b : Mat B D K}
    (ha : n.Free H F a) (hb : n.Free G L b) (x : I → Mat A B K) :
    n.taste S d H L (fun i => a ◆ x i ◆ b) ≤ n.taste S d F G x := by
  rw [taste,tray_left,tray_right]
  exact ((ha.kron h.id).left hd _ _).trans (hb.right hd _ _)

theorem taste_mul {x : Mat A B K} {y : I → Mat C D K}
    (hx : n.w d 0 F G x ≠ ∞) (hy : n.taste S d H L y ≠ ∞) :
    n.taste S d (F.prod H) (G.prod L) (fun i => x ⍟ y i) = n.w d 0 F G x * n.taste S d H L y := by
  have k := w_kron hx hy
  rw [add_zero] at k
  refine Eq.trans ?_ k
  symm; refine n.w_reindex _ (.assoc _ _ _) (F.inlay_assoc H S) _ _ ?_
  exact fun _ _ _ => rfl

end Market

/-- Larger market on space P, restricting exactly on the base. -/
structure Stereo (m : Hub J K) (P : Type) where
  p : J → TF P K
  inc : Base → P
  compat (j) (a : Ten Base K) : p j (a.push inc) = m.p j a

namespace Stereo
variable {m : Hub J K} (g : Stereo m P)

@[instance_reducible] def market : Market J P K := ⟨m.u,g.p⟩

theorem cost (F : Deck Base A) (G : Deck Base B) (x : Mat A B K) :
    (F.map g.inc).cost (G.map g.inc) g.market.p x = F.cost G m.p x := by
  funext j
  rw [Deck.cost,Deck.cost,Deck.tensor_map]; exact g.compat ..

theorem free {F : Deck Base A} {G : Deck Base B} {x : Mat A B K}
    (h : m.Free F G x) : g.market.Free (F.map g.inc) (G.map g.inc) x := by
  rw [Market.Free,g.cost]; exact h

variable (r : Pulse m) (S : Format P I)

@[instance_reducible] def shelf : Deck P (gray I : Shape J) := Deck.full fun _ => S

def hear (F : Col m A) (G : Col m B) (x : I → Mat A B K) :=
  g.market.taste (shelf S) r.d (F.deck.map g.inc) ((G.deck.atPos r.remote).map g.inc) x

theorem bid (F : Col m A) (G : Col m B) (x : Mat A B K) :
    r.bid F G x = g.market.w r.d 0 (F.deck.map g.inc) ((G.deck.atPos r.remote).map g.inc) x := by
  rw [Market.w,g.cost]; rfl

variable {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

theorem mono (x : I → Mat A B K) {a b} (ha : H.Free F a) (hb : G.Free L b) :
    g.hear r S H L (fun i => a ◆ x i ◆ b) ≤ g.hear r S F G x :=
  Market.taste_mono (g.market.plain_full _) r.pos (g.free ha.raw) (g.free (hb.place _)) x

theorem perm {e : Reindex A C} {f : Reindex B D}
    (he : H.Free F (e.mat K)) (hf : L.Free G (f.mat K))
    (x : I → Mat A B K) (y : I → Mat C D K)
    (h : ∀ i j a b, x i j a b = y i j (e j a) (f j b)) :
    g.hear r S F G x = g.hear r S H L y := by
  apply le_antisymm
  · apply le_trans _ (g.mono r S y he.tr hf)
    have : (fun i => (e.mat K).tr ◆ y i ◆ f.mat K) = x := by ext; simp [h]
    rw [this]
  · apply le_trans _ (g.mono r S x he hf.tr)
    have : (fun i => e.mat K ◆ x i ◆ (f.mat K).tr) = y := by ext; simp [h]
    rw [this]

theorem cross {x : Mat A B K} {z : I → Mat C D K}
    (hx : r.FiniteBid F G x) (hz : g.hear r S H L z ≠ ∞) :
    g.hear r S (F.prod H) (G.prod L) (fun i => x ⍟ z i) =
      r.bid F G x * g.hear r S H L z := by
  rw [hear,g.bid]
  have k := hx.ne
  rw [g.bid] at k
  simp only [Col.prod,Deck.atPos,Deck.map_prod]
  exact Market.taste_mul k hz

def play (x : I → Mat A B K) := g.hear r S (m.here A) (m.here B) x

theorem play_eq (x : I → Mat A B K) :
    g.play r S x =
      g.market.taste (shelf S) r.d (.leg (g.inc 0) _) (.leg (g.inc r.remote) _) x := by
  have h (A : Shape J) (f : Base → P) :
      (Deck.leg (f 0) A).Inlay ((m.here A).deck.map f) (fun _ a => a) := by
    rw [← Deck.map_leg]
    exact Deck.Inlay.map (by intro j p a b; simp) _
  have a := (h A g.inc).prod (shelf (J:=J) S).inlay_id
  have b := h B (fun z => g.inc (z + r.remote))
  dsimp only [play,hear,Market.taste,Market.w,Deck.atPos]
  rw [Deck.map_map]
  congr 1
  simpa using Deck.cost_inlay g.market.p a b (tray x)

end Stereo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
