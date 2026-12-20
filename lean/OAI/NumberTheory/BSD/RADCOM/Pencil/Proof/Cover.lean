module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Decompose

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C}
  {S : Finset ℕ} {u v d e : HMat ℕ} {ι κ : Type} {a : ι → T.A} {b : κ → T.A}

namespace Cover

theorem go (ha : Cover T S d a) (hf : F.Lex) (hs : S ⊆ F.supp) (hu : u ∈ F.dom) :
    u+d ∈ F.dom :=
  hf.add hu (ha.width.mono hs) ha.nonneg

theorem here (ha : Cover T S d a) (u : HMat ℕ) (i) : a i ∈ T.H (u+d-u) := by
  simpa using ha.mem i

theorem detect (ha : Cover T S d a) (hf : F.Lex) (hs : S ⊆ F.supp)
    (hu : u ∈ F.dom) {x y : C.El}
    (hx : x ∈ (F.obj u).full) (hy : y ∈ (F.obj u).full)
    (h : ∀ i, F.map u (u+d) (a i) x = F.map u (u+d) (a i) y) :
    x = y :=
  sub_eq_zero.mp (ha.inj hf hs hu (add_sub_cancel_left u d) _ (Cut.sub_mem _ hx hy)
    (fun i => by rw [map_sub, h, sub_self]))

theorem detect_product (ha : Cover T S d a) (hb : Cover T S e b)
    (hf : F.Lex) (hs : S ⊆ F.supp) (hu : u ∈ F.dom) {x y : C.El}
    (hx : x ∈ (F.obj u).full) (hy : y ∈ (F.obj u).full)
    (h : ∀ i j, F.map u (u+(d+e)) (b j*a i) x = F.map u (u+(d+e)) (b j*a i) y) :
    x = y := by
  have hv := ha.go hf hs hu
  have hw := hb.go hf hs hv
  refine ha.detect hf hs hu hx hy (fun i => hb.detect hf hs hv (by wt) (by wt) ?_)
  intro j
  rw [hf.map_comp_apply hu hv hw (ha.here _ i) (hb.here _ j),
    hf.map_comp_apply hu hv hw (ha.here _ i) (hb.here _ j),
    add_assoc, h]

theorem product [T.Laws] (ha : Cover T S d a) (hb : Cover T S e b) :
    Cover T S (d+e) (fun ij : ι × κ => b ij.2*a ij.1) where
  width := ha.width.add hb.width
  nonneg := add_nonneg ha.nonneg hb.nonneg
  mem ij := by
    rw [add_comm]
    exact T.mul_mem (hb.mem ij.2) (ha.mem ij.1)
  inj := by
    intro C F u v hf hs hu eq x hx h
    obtain rfl := sub_eq_iff_eq_add'.mp eq
    exact ha.detect_product hb hf hs hu hx (Cut.zero_mem _)
      (fun i j => by rw [map_zero]; exact h (i,j))
  lift := by
    intro C F u v hf hs hu eq y hy comp
    have eqv : v = u+d+e := by rw [add_assoc]; exact sub_eq_iff_eq_add'.mp eq
    have step {w} (hw : w ∈ F.dom) : w+(d+e) ∈ F.dom := by
      rw [← add_assoc]; exact hb.go hf hs (ha.go hf hs hw)
    have hv : v ∈ F.dom := by rw [eqv, add_assoc]; exact step hu
    let c := fun ij : ι × κ => b ij.2 * a ij.1
    have hc ij : c ij ∈ T.H (v+(d+e)-v) := by
      rw [add_sub_cancel_left, add_comm]; exact T.mul_mem (hb.mem _) (ha.mem _)
    -- The y-family inherits any two-term relation on the product column.
    have rel {w} (hw : w ∈ F.dom) {s t} (s' : s ∈ T.H (w-v)) (t' : t ∈ T.H (w-v))
        (ij kl : ι × κ) (h : s * c ij = t * c kl) :
        F.map v w s (y ij) = F.map v w t (y kl) := by
      have flip {s} (s' : s ∈ T.H (w-v)) (ij mn : ι × κ) :
          F.map w (w+(d+e)) (c mn) (F.map v w s (y ij)) =
            F.map v (w+(d+e)) (s * c ij) (y mn) := by
        have s'' : s ∈ T.H (w+(d+e)-(v+(d+e))) := by simpa using s'
        have swap : F.map v _ (c mn) (y ij) =
            F.map v (v+(d+e)) (c ij) (y mn) := comp mn ij
        rw [hf.map_square_apply hv hw (step hv) (step hw) s' (hc mn) (by simp),
          swap, hf.map_comp_apply hv (step hv) (step hw) (hc ij) s'']
      refine ha.detect_product hb hf hs hw (by wt) (by wt) ?_
      intro m n
      change F.map _ _ (c (m,n)) _ = F.map _ _ (c (m,n)) _
      rw [flip s', flip t', h]
    have hv₁ := ha.go hf hs hu
    have diff : v - (u+d) = e := by rw [eqv, add_sub_cancel_left]
    -- First factor out the b column.
    have stage i : ∃ z ∈ (F.obj (u+d)).full, ∀ j, F.map (u+d) v (b j) z = y (i,j) :=
      hb.lift hf hs hv₁ diff _ (fun j => hy (i,j)) (fun j l =>
        rel (hb.go hf hs hv) (hb.here _ j) (hb.here _ l) _ _
          (mul_left_comm (b j) (b l) (a i)))
    choose z hz ez using stage
    have bm j : b j ∈ T.H (v-(u+d)) := by rw [diff]; exact hb.mem j
    have compat i k : F.map (u+d) (u+d+d) (a i) (z k) =
        F.map (u+d) (u+d+d) (a k) (z i) := by
      have h₂ := ha.go hf hs hv₁
      refine hb.detect hf hs h₂ (by wt) (by wt) ?_
      intro j
      have hw := ha.go hf hs hv
      rw [show u+d+d+e = v+d by rw [eqv, add_right_comm],
        hf.map_square_apply hv₁ h₂ hv hw (ha.here _ i) (bm j) (by abel),
        hf.map_square_apply hv₁ h₂ hv hw (ha.here _ k) (bm j) (by abel), ez, ez]
      apply rel hw (ha.here _ i) (ha.here _ k)
      change a i * (b j * a k) = a k * (b j * a i)
      rw [mul_comm, mul_assoc, mul_left_comm]
    obtain ⟨x,hx,ex⟩ := ha.lift hf hs hu (add_sub_cancel_left u d) z hz compat
    refine ⟨x,hx,?_⟩
    rintro ⟨i,j⟩
    change F.map u v (b j * a i) x = _
    rw [← hf.map_comp_apply hu hv₁ hv (ha.here _ i) (bm j), ex, ez]

theorem reindex (ha : Cover T S d a) (e : κ ≃ ι) :
    Cover T S d (a ∘ e) where
  width := ha.width
  nonneg := ha.nonneg
  mem j := ha.mem (e j)
  inj hf hs hu eq x hx h := ha.inj hf hs hu eq x hx
    (by rintro i; obtain ⟨j,rfl⟩ := e.surjective i; exact h j)
  lift hf hs hu eq y hy h := by
    obtain ⟨x,hx,ex⟩ := ha.lift hf hs hu eq (fun i => y (e.symm i)) (fun i => hy _) (by
      intro i k
      simpa using h (e.symm i) (e.symm k))
    exact ⟨x,hx,fun j => by simpa using ex (e j)⟩

theorem one [T.Laws] : Cover T S 0 (fun _ : Fin 1 => 1) where
  width := .zero
  nonneg := le_rfl
  mem _ := T.one_mem
  inj := by
    intro C F u v hf _ hu eq x hx h
    obtain rfl := sub_eq_zero.mp eq
    have e : F.map v v 1 x = 0 := h 0
    rwa [hf.map_one hu, Ob.id_apply hx] at e
  lift := by
    intro C F u v hf _ hu eq y hy _
    obtain rfl := sub_eq_zero.mp eq
    refine ⟨_,hy 0,?_⟩
    intro i
    rw [hf.map_one hu, Ob.id_apply (hy 0), Subsingleton.elim i 0]

theorem pencil {s t} (p : T.Pencil d s t) (hon : d.On S) (hd : d.Step) :
    Cover T S d (fun i : Fin 2 => if i = 0 then s else t) where
  width := hd.width hon
  nonneg := hd.nonneg
  mem i := by
    by_cases h : i = 0
    · simpa [h] using p.left
    · simpa [h] using p.right
  inj := by
    intro C F u v hf hs hu eq x hx h
    obtain rfl := sub_eq_iff_eq_add'.mp eq
    exact (hf.lexAt hu (hon.mono hs) hd p).eq_zero hx (h 0) (h 1)
  lift := by
    intro C F u v hf hs hu eq y hy h
    obtain rfl := sub_eq_iff_eq_add'.mp eq
    obtain ⟨x,hx,h₁,h₂⟩ :=
      (hf.lexAt hu (hon.mono hs) hd p).lift (hy 0) (hy 1) (h 1 0)
    refine ⟨x,hx,?_⟩
    intro i
    fin_cases i
    · exact h₁
    · exact h₂

end Cover

public theorem Proof.cover [T.Laws] (hd : d.Width S) (h : 0 ≤ d) :
    ∃ c : Fin (2 ^ S.card) → T.A, Cover T S d c := by
  obtain ⟨f,hf,hon,e⟩ := hd.exists_sum_steps h
  rw [e]
  suffices ∀ l : Finset ℕ, ∃ c : Fin (2 ^ l.card) → T.A, Cover T S (∑ i ∈ l, f i) c from
    this S
  intro l
  induction l using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, pow_zero]
    exact ⟨_, Cover.one⟩
  | @insert i l hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    obtain ⟨c,hc⟩ := ih
    obtain ⟨s,t,p⟩ := T.exists_pencil (hf i)
    exact ⟨_, ((Cover.pencil p (hon i) (hf i)).product hc).reindex finProdFinEquiv.symm⟩

end OAI.NumberTheory.BSD.RADCOM.Pen
