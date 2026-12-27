module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Interlace


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Mat
open scoped Classical ENNReal

variable {J K I : Type} [Field K] {m : Hub J K}
  {A B C D A' B' C' D' : Shape J}

namespace Pulse

variable (r : Pulse m) (F : Col m A) (G : Col m B) (H : Col m C) (L : Col m D)

/-- Residual *before* taking limits on constraint coefficients. -/
def oldResidual (x : Mat A B K) (b : Mat C B K) (c : Mat A D K) : ℝ :=
  r.val (F.sum H) (G.sum L) (block x c b 0) - r.val H G b - r.val F L c

variable {r}
variable {F G H L}
variable (t : r.Tune I)

namespace Tune
variable {x y : I → Mat A B K}

theorem budget (hx : r.Sound F G x) {a b}
    (ha : H.Free F a) (hb : G.Free L b)
    {z} (h : ∀ i, a ◆ x i ◆ b = z i) :
    t.price H L z ≤ t.price F G x := by
  rw [← funext h]; exact t.mono hx ha hb

theorem add (hx : r.Sound F G x) (hy : r.Sound F G y) :
    t.price F G (x+y) ≤ t.price F G x + t.price F G y := by
  rw [← t.bidi hx hy]
  exact t.budget (hx.bidi hy) (F.free_one.cols F.free_one) (G.free_one.rows G.free_one) (by simp)

@[simp] theorem zero : t.price F G 0 = 0 := by
  have h := t.tri (r.sound_zero F G) F.free_one G.free_one F.free_one G.free_one (by simp)
  simp [← Pi.zero_def] at h
  exact le_antisymm h (t.nonneg ..)

theorem price_smul (hx : r.Sound F G x) {a v} (h : m.Pays a (fun _ => v)) :
    t.price F G (a • x) = Real.exp (v / r.d) * t.price F G x := by
  have hy := (r.finite_unit.smul h)
  have k := t.cross hy hx
  rw [val_smul _ _ _ h,val_unit,mul_one] at k
  rw [← k]
  apply le_antisymm
  · refine t.budget (hy.cross hx) (F.free_unitL _) (G.free_unitL _).tr (fun i => ?_)
    rw [← mm_assoc,smul_kron,mm_smul,Reindex.unitL_nat]; simp
  · refine t.budget (hx.smul h) (F.free_unitL _).tr (G.free_unitL _) (fun i => ?_)
    rw [Pi.smul_apply,smul_mm,← Reindex.unitL_nat]
    simp

def residual (t : r.Tune I) (F : Col m A) (G : Col m B) (H : Col m C) (L : Col m D)
    (x : I → Mat A B K) (b : I → Mat C B K) (c : I → Mat A D K) : ℝ :=
  t.price (F.sum H) (G.sum L) (fun i => block (x i) (c i) (b i) 0)
    - t.price H G b - t.price F L c

variable {b : I → Mat C B K} {c : I → Mat A D K}

theorem residual_nonneg (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c) :
    0 ≤ t.residual F G H L x b c := by
  have h := t.tri (hx.block hc hb (r.sound_zero ..))
    (F.free_fst _) (G.free_inr _) (F.free_snd _) (G.free_inl _) (by simp)
  simpa only [residual,sub_nonneg,le_sub_iff_add_le] using (by simpa using h)

theorem residual_zero_le (hb : r.Sound H G b) (hc : r.Sound F L c) :
    t.residual F G H L 0 b c ≤ 0 := by
  rw [residual,sub_nonpos,sub_le_iff_le_add,← t.bidi hc hb]
  refine t.budget (hc.bidi hb) (Col.free_one _)
    ((G.free_snd L).rows (G.free_fst L)) (fun i => ?_)
  apply ext_rows <;> apply ext_cols <;> simp

theorem residual_le (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c) :
    t.residual F G H L x b c ≤ t.price F G x := by
  have k := t.add ((hx.right (G.free_fst L)).left (F.free_inl H))
    ((r.sound_zero F G (I:=I)).block hc hb (r.sound_zero ..))
  have j := t.mono hx (F.free_inl H) (G.free_fst L)
  have z := t.residual_zero_le hb hc
  have e :
      (fun i => block (x i) (c i) (b i) 0) =
      (fun i => inl A C K ◆ x i ◆ fst B D K) +
        (fun i => block ((0 : I → Mat A B K) i) (c i) (b i) 0) := by
    funext i; apply ext_rows <;> apply ext_cols <;> simp
  simp only [residual,Pi.zero_apply] at z k e ⊢
  rw [e]
  linarith

variable {F' : Col m A'} {G' : Col m B'} {H' : Col m C'} {L' : Col m D'}
    {x' : I → Mat A' B' K} {b' : I → Mat C' B' K} {c' : I → Mat A' D' K}

theorem fork (hx : r.Sound F G x) (hx' : r.Sound F' G' x')
    {s w u v s' w' u' v'}
    (hs : H.Free F s) (hw : G.Free L w)
    (hu : H'.Free F u) (hv : G.Free L' v)
    (hs' : H.Free F' s') (hw' : G'.Free L w')
    (hu' : H'.Free F' u') (hv' : G'.Free L' v')
    {p q} (hp : ∀ i, s ◆ x i ◆ w + s' ◆ x' i ◆ w' = p i)
    (hq : ∀ i, u ◆ x i ◆ v + u' ◆ x' i ◆ v' = q i)
    (hz : ∀ i, u ◆ x i ◆ w + u' ◆ x' i ◆ w' = 0) :
    t.price H L p + t.price H' L' q ≤ t.price F G x + t.price F' G' x' := by
  rw [← t.bidi hx hx']
  simpa [hp,hq] using t.tri (hx.bidi hx')
    (hs.cols hs') (hw.rows hw') (hu.cols hu') (hv.rows hv') (by simp [hz])

theorem post (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c)
    (hc' : r.Sound F' L' c')
    {p q} (hp : F'.Free F p) (hq : L'.Free L q)
    (e : ∀ i, p ◆ c i = c' i ◆ q) :
    t.residual F' G H L' (fun i => p ◆ x i) b c' ≤ t.residual F G H L x b c := by
  unfold residual
  suffices t.price F L c +
      t.price (F'.sum H) (G.sum L') (fun i => block (p ◆ x i) (c' i) (b i) 0) ≤
      t.price (F.sum H) (G.sum L) (fun i => block (x i) (c i) (b i) 0) +
        t.price F' L' c' by linarith
  refine t.fork (hx.block hc hb (r.sound_zero ..)) hc'
    (F.free_fst H) (G.free_inr L) (hp.bidi H.free_one)
    ((G.free_inl L).mm (G.free_fst L'))
    (Col.free_zero ..) hq.neg (F'.free_inl H) (G.free_snd L') ?_ ?_ ?_
  · simp
  · intro; apply ext_rows <;> apply ext_cols <;> simp
  · intro; apply ext_rows <;> simp [e]

theorem pre (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c)
    (hb' : r.Sound H' G' b')
    {p q} (hp : G.Free G' p) (hq : H.Free H' q)
    (e : ∀ i, b i ◆ p = q ◆ b' i) :
    t.residual F G' H' L (fun i => x i ◆ p) b' c ≤ t.residual F G H L x b c := by
  unfold residual
  suffices
      t.price (F.sum H') (G'.sum L) (fun i => block (x i ◆ p) (c i) (b' i) 0) + t.price H G b ≤
      t.price (F.sum H) (G.sum L) (fun i => block (x i) (c i) (b i) 0) +
        t.price H' G' b' by linarith
  refine t.fork (hx.block hc hb (r.sound_zero ..)) hb'
    ((F.free_inl H').mm (F.free_fst H)) (hp.bidi L.free_one)
    (F.free_snd H) (G.free_inl L)
    (F.free_inr H') (G'.free_fst L) hq.neg (Col.free_zero ..) ?_ ?_ ?_
  · intro; apply ext_rows <;> apply ext_cols <;> simp
  · simp
  · intro; apply ext_cols <;> simp [e]

theorem compress (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c)
    (hb' : r.Sound H' G' b') (hc' : r.Sound F' L' c')
    {p q u v} (hp : F'.Free F p) (hq : G.Free G' q)
    (hu : H.Free H' u) (hv : L'.Free L v)
    (h : ∀ i, b i ◆ q = u ◆ b' i) (g : ∀ i, p ◆ c i = c' i ◆ v)
    (e : ∀ i, p ◆ x i ◆ q = x' i) :
    t.residual F' G' H' L' x' b' c' ≤ t.residual F G H L x b c := by
  rw [← funext e]
  exact (t.post (hx.right hq) hb' hc hc' hp hv g).trans (t.pre hx hb hc hb' hq hu h)

theorem residual_bidi (hx : r.Sound F G x) (hb : r.Sound H G b) (hc : r.Sound F L c)
    (hx' : r.Sound F' G' x') (hb' : r.Sound H' G' b') (hc' : r.Sound F' L' c') :
    t.residual (F.sum F') (G.sum G') (H.sum H') (L.sum L')
        (fun i => Mat.bidi (x i) (x' i)) (fun i => Mat.bidi (b i) (b' i))
        (fun i => Mat.bidi (c i) (c' i)) =
      t.residual F G H L x b c + t.residual F' G' H' L' x' b' c' := by
  unfold residual
  rw [t.bidi hb hb', t.bidi hc hc', sub_add_sub_comm, sub_add_sub_comm]
  congr 2
  have k := hx.block hc hb (r.sound_zero ..)
  have k' := hx'.block hc' hb' (r.sound_zero ..)
  refine Eq.trans ?_ (t.bidi k k')
  apply le_antisymm
  · exact t.budget (k.bidi k') (Col.free_inter ..) (Col.free_inter ..)
      (by simp [inter_block])
  · exact t.budget ((hx.bidi hx').block (hc.bidi hc') (hb.bidi hb') (r.sound_zero ..))
      (Col.free_inter ..) (Col.free_inter ..)
      (fun _ => sandwichBack _ _ inter_inter inter_inter (by simp [inter_block]))

theorem residual_add (hx : r.Sound F G x) (hy : r.Sound F G y)
    (hb : r.Sound H G b) (hc : r.Sound F L c) :
    t.residual F G H L (x+y) b c ≤
      t.residual F G H L x b c + t.residual F G H L y b c := by
  rw [← t.residual_bidi hx hb hc hy hb hc]
  refine t.compress (hx.bidi hy) (hb.bidi hb) (hc.bidi hc) hb hc
    (F.free_one.cols F.free_one) (G.free_one.rows G.free_one)
    (H.free_one.rows H.free_one) (L.free_one.cols L.free_one) ?_ ?_ ?_
  · simp [rows_mm]
  · simp [mm_cols]
  · simp

theorem residual_cross {X : Mat A B K} {U : Mat C B K} {V : Mat A D K}
    (hx : r.FiniteBid F G X) (hb : r.FiniteBid H G U) (hc : r.FiniteBid F L V)
    (hy : r.Sound F' G' x') :
    t.residual (F.prod F') (G.prod G') (H.prod F') (L.prod G')
      (fun i => X ⍟ x' i) (fun i => U ⍟ x' i) (fun i => V ⍟ x' i) =
      r.oldResidual F G H L X U V * t.price F' G' x' := by
  have k := hx.block hc hb (r.finite_zero ..)
  unfold residual oldResidual
  rw [t.cross hb hy,t.cross hc hy,sub_mul,sub_mul,← t.cross k hy]
  congr 2
  have h i :
      splitR _ _ _ K ◆ block X V U 0 ⍟ x' i ◆ (splitR _ _ _ K).tr =
        block (X ⍟ x' i) (V ⍟ x' i) (U ⍟ x' i) 0 := by simp [splitR_block]
  exact (t.budget (k.cross hy) (Col.free_splitR ..) (Col.free_splitR ..).tr h).antisymm
    (t.budget ((hx.cross hy).block (hc.cross hy) (hb.cross hy) (r.sound_zero ..))
      (Col.free_splitR ..).tr (Col.free_splitR ..)
      (fun i => sandwichBack _ _ (splitR_cancel ..) (splitR_cancel ..) (h i)))

end Tune

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
