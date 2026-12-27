module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Carry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.DisplayImpl.DisplayImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Canvas
open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Topology Function

namespace Spectate

section

variable {σ τ : Scale} {R : Copies σ τ} {c : Coords σ} {c' : Coords τ}
    (r : ∀ n, c' n → R.blocks n × c n)

/-- Assembly by routing coordinates. -/
def route : R.Move c c' := fun n =>
  { toFun := fun x k => x (r n k).1 (r n k).2
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem safe_route {F : Level} {p : Pole} (hp : p.Valid F) :
    (route r).Safe F p F (p+0) := by
  rw [add_zero]
  refine ⟨hp,hp,?_⟩
  intro I x hx
  exact (R.resize_bound hx).reindex (fun n (k : I n × c' n) => ((k.1,(r n k.2).1),(r n k.2).2))

theorem faithful_route {F : Level} (hr : ∀ n, Surjective (r n)) :
    (route r).Faithful F := Eventually.of_forall fun n _ _ _ _ h => by
  funext b j
  obtain ⟨k,hk⟩ := hr n (b,j)
  simpa [route,hk] using congrFun h k

end

open Classical

variable {ι κ : Type} (f : ι → κ) (Q : κ → Pencil) (b : κ → ℚ) (n : ℕ)

abbrev Extra := {k // k ∉ Set.range f}
abbrev Fresh := Box (fun k : Extra f => Q k) (fun k => b k) n

def unpair (h : Injective f) : ι ⊕ Extra f ≃ κ :=
  (Equiv.sumCongr (Equiv.ofInjective f h) (Equiv.refl _)).trans (Equiv.sumCompl _)

def proj (m : Box Q b n) : Fresh f Q b n × Box (Q ∘ f) (b ∘ f) n :=
  (fun k => m k, fun i => m (f i))

theorem surjective_proj (h : Injective f) : Surjective (proj f Q b n) := by
  let e := ((Equiv.piCongrLeft' (fun k => (Q k).HMon (degrees Q b n k))
    (unpair f h).symm).trans (Equiv.sumPiEquivProdPi _)).trans (Equiv.prodComm _ _)
  exact e.surjective

abbrev Rest (i : κ) :=
  Box (fun k : {k // k ≠ i} => Q k) (fun k => b k) n

def tail (h : Injective f) (i : ι) (m : Rest Q b n (f i)) :
    Fresh f Q b n × Rest (Q ∘ f) (b ∘ f) n i :=
  (fun k => m ⟨k,fun e => k.2 ⟨_,e.symm⟩⟩, fun j => m ⟨f j,h.ne j.2⟩)

theorem tail_split (h : Injective f) (i : ι) (m : Rest Q b n (f i)) (k) :
    proj f Q b n ((split Q b (f i) n).symm (k,m)) =
      ((tail f Q b n h i m).1,
        (split (Q ∘ f) (b ∘ f) i n).symm (k,(tail f Q b n h i m).2)) := by
  generalize e : (split Q b (f i) n).symm (k,m) = z
  rw [Equiv.symm_apply_eq] at e
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp e
  exact Prod.ext rfl (((split (Q ∘ f) (b ∘ f) i n).eq_symm_apply).mpr rfl)

theorem surjective_tail (h : Injective f) (i : ι) : Surjective (tail f Q b n h i) := by
  rintro ⟨x,y⟩
  let k : (Q (f i)).HMon (degrees Q b n (f i)) := Classical.ofNonempty
  obtain ⟨z,e⟩ := surjective_proj f Q b n h (x,(split (Q ∘ f) (b ∘ f) i n).symm (k,y))
  obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp e
  have e₃ := congrArg Prod.snd ((split (Q ∘ f) (b ∘ f) i n).eq_symm_apply.mp e₂)
  exact ⟨(split Q b (f i) n z).2,Prod.ext e₁ e₃⟩

def win (h : Injective f) (i : ι) (m) (w : Window Q b (f i) n m) :
    Fresh f Q b n × Window (Q ∘ f) (b ∘ f) i n m :=
  let v := tail f Q b n h i w.2
  (v.1,(w.1,v.2))

theorem surjective_win (h : Injective f) (i : ι) (m) : Surjective (win f Q b n h i m) := by
  rintro ⟨x,j,y⟩
  obtain ⟨z,e⟩ := surjective_tail f Q b n h i (x,y)
  exact ⟨(j,z),by simp [win,e]⟩

variable [Fintype ι] [Fintype κ]

theorem switch (h : Injective f) (i : ι) (x : (Q (f i)).Point) (m)
    (z : Fresh f Q b n → Box (Q ∘ f) (b ∘ f) n → Qbar) (w) :
    (let v := win f Q b n h i m w
     (matrix (Q ∘ f) (b ∘ f) i x n 0 m).mulVec (z v.1) v.2) =
    (matrix Q b (f i) x n 0 m).mulVec (fun k => z (proj f Q b n k).1 (proj f Q b n k).2) w := by
  simp only [win,matrix,block_mulVec,Equiv.refl_apply]
  simp only [tail_split f Q b n h]
  rfl

theorem volume_fresh (h : Injective f) :
    volume (b ∘ f) * volume (fun k : Extra f => b k) = volume b := by
  simp only [volume_eq_prod]
  rw [← Equiv.prod_comp (unpair f h) (fun k => (b k : ℝ)), Fintype.prod_sum_type]
  rfl

variable (C : Canvas)

@[instance_reducible] def copies (h : Injective f) (hb : ∀ j, 0 < b j) :
    Copies (C.scale ι) (C.scale κ) where
  blocks := ⟨Fresh f Q b⟩
  factor := volume (fun k : Extra f => b k)
  pos := volume_pos fun _ => hb _
  same := rfl
  k := rfl
  limit := by
    have hv : (fun k : Extra f => b k)⁺ = (fun k : Extra f => b k) :=
      posPart_of_nonneg (show 0 ≤ fun k : Extra f => b k from fun _ => (hb _).le)
    have ht := tendsto_card_box (fun k : Extra f => Q k) (fun k => b k) C.u
    rw [hv] at ht
    apply ht.congr
    intro n
    have hk : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [div_eq_div_iff (pow_ne_zero _ hk) ((C.scale κ).s_pos n).ne',
        scale_s, scale_s, ← Nat.card_congr (unpair f h), Nat.card_sum, pow_succ,
        pow_add, pow_succ]
    ring!

def carry (h : Injective f) (hb : ∀ j, 0 < b j) :
    Carry (copies f Q b C h hb) 0 f Q (b ∘ f) b where
  le := le_rfl
  valid := .zero
  width := Pole.width_zero
  vol := by
    rw [posPart_of_nonneg (show 0 ≤ b ∘ f from fun i => (hb _).le),
        posPart_of_nonneg (show 0 ≤ b from fun i => (hb _).le),
        div_mul_eq_mul_div, ← volume_fresh f b h]
    rfl
  move := route (proj f Q b)
  safe := safe_route _
  faithful := faithful_route _ fun n => surjective_proj f Q b n h
  blade i t := by
    refine ⟨route (fun n => win f Q b n h i (rows t n)),
      safe_route _, faithful_route _ (fun n => surjective_win f Q b n h i _),?_⟩
    intro x n z
    exact funext (switch f Q b n h i x _ z)

end Spectate

theorem enough {ι : Type} {P : ι → Pencil} [∀ i, (P i).IsArith] (e : Term (Marker P)) :
    ∀ᶠ F in atTop, ∀ m ∈ e.vars, m.AtLevel F := by
  apply (eventually_all_finset _).mpr
  intro m _
  cases m with
  | pin d => exact d.eventually_atLevel.mono fun _ h _ => h
  | jet i x => exact (P i).eventually_goodPoint x

public theorem reference_rename {ι κ : Type} [Finite ι] [Finite κ]
    {P : ι → Pencil} {Q : κ → Pencil} {a : ι → ℚ} {b : κ → ℚ}
    (f : ι → κ) (hf : Function.Injective f) (hP : ∀ i, P i = Q (f i))
    (ha : ∀ i, a i = b (f i))
    (hQ : ∀ j, (Q j).IsArith) (hb : ∀ j, 0 < b j)
    (u : Factorial) (w : ℝ) (e : Term (Marker P)) (t : ℝ) :
    reference u Q b w (e.rename (Marker.map f hP)) t = reference u P a w e t := by
  obtain rfl : P = Q ∘ f := funext hP
  obtain rfl : a = b ∘ f := funext ha
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have : ∀ i, ((Q ∘ f) i).IsArith := fun i => hQ _
  let e' : Term (Marker Q) := e.rename (Marker.map f hP)
  obtain ⟨F,he,he'⟩ := ((enough e).and (enough e')).exists
  let C : Canvas := ⟨u,F,1,zero_lt_one⟩
  have hp : (w • Pole.H).Valid C.F := Pole.Valid.H.smul _
  have ht := (Spectate.carry f Q b C hf hb).size_eval hp e he t
  rw [add_zero, DisplayImpl.size_eval _ hp he', DisplayImpl.size_eval _ hp he,
      Pole.width_smul,Pole.width_H,mul_one,show C.c = 1 from rfl,div_one,div_one,
      mul_right_comm (volume (b ∘ f))] at ht
  have hv : volume (b ∘ f) * (Spectate.copies f Q b C hf hb).factor = volume b :=
    Spectate.volume_fresh f b hf
  rw [hv] at ht
  exact mul_left_cancel₀ (volume_pos hb).ne' ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
