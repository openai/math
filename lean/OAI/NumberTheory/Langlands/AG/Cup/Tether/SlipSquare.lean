module

public import OAI.NumberTheory.Langlands.AG.Cup.Tether.Slip
public import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleTether

/-!
# Laws of slipping along a square with locally étale gap
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace Cup.Tether

variable {k : Type} [Field k]
variable {O O' D D' : Space k}
variable {q : O' ⟶ O} {p : D' ⟶ D} {a : O' ⟶ D'} {b : O ⟶ D}

/-- Criterion for slipping. -/
structure SlipSquare (e : a ≫ p = q ≫ b) (d : ℤ) : Prop where
  source : Charted O'
  target : Charted O
  rep : PQPRep p
  room : Room p d
  gap {W : Space k} {u : W ⟶ D'} {v : W ⟶ O}
    (t : IsPullback u v p b) (i : O' ⟶ W)
    (hi : i ≫ u = a) (hv : i ≫ v = q) : MiniEtale i

namespace SlipSquare

variable {X X' Y Y' : Space k} {x : X ⟶ O} {x' : X' ⟶ O'} {r : X' ⟶ X}

/-- Midpoint over a test pullback square. -/
structure Mid (e : a ≫ p = q ≫ b) (s : IsPullback x' r q x) where
  W : Space k
  u : W ⟶ D'
  v : W ⟶ X
  pb : IsPullback u v p (x ≫ b)
  i : X' ⟶ W
  left : i ≫ u = x' ≫ a
  right : i ≫ v = r

def mid (e : a ≫ p = q ≫ b) (s : IsPullback x' r q x) : Mid e s where
  W := pb p (x ≫ b)
  u := pb.fst ..
  v := pb.snd ..
  pb := pb.isPullback ..
  i := (pb.isPullback ..).lift (x' ≫ a) r (by
    rw [Category.assoc, e, ← Category.assoc, s.w, Category.assoc])
  left := (pb.isPullback ..).lift_fst ..
  right := (pb.isPullback ..).lift_snd ..

variable {d : ℤ} {e : a ≫ p = q ≫ b} {s : IsPullback x' r q x}
variable {y : Y ⟶ O} {y' : Y' ⟶ O'} {f : Y' ⟶ Y} {t : IsPullback y' f q y}
variable {j : Y ⟶ X} {j' : Y' ⟶ X'}

lemma cross (c : Mid e s) (g : Mid e t) (l : IsPullback j' f r j)
    (w : j ≫ x = y) (w' : j' ≫ x' = y') :
    ∃ J : g.W ⟶ c.W, J ≫ c.u = g.u ∧ IsPullback J g.v c.v j ∧
      IsPullback j' g.i c.i J := by
  obtain ⟨J,hJ,lv⟩ : ∃ J, J ≫ c.u = g.u ∧ IsPullback J g.v c.v j := by
    refine ⟨c.pb.lift g.u (g.v ≫ j) (by
        rw [g.pb.w,Category.assoc,← Category.assoc j,w]),
      c.pb.lift_fst .., .of_right ?_ (c.pb.lift_snd ..) c.pb⟩
    rw [IsPullback.lift_fst,← Category.assoc j,w]
    exact g.pb
  refine ⟨J,hJ,lv,.of_bot (by rw [c.right,g.right]; exact l) ?_ lv⟩
  apply c.pb.hom_ext
  · rw [Category.assoc,c.left,← Category.assoc,w',Category.assoc,hJ,g.left]
  · rw [Category.assoc,c.right,l.w,Category.assoc,lv.w,← Category.assoc,g.right]

variable [ChartDimAPI k] [MiniEtaleAPI k]

lemma mini (h : SlipSquare e d) (c : Mid e s) (hx : Charted X) : MiniEtale c.i := by
  let c₀ := mid e (.id_horiz q)
  have h₀ : MiniEtale c₀.i := h.gap (u := c₀.u) (v := c₀.v)
    (by simpa only [Category.id_comp] using c₀.pb) _ (by rw [c₀.left,Category.id_comp]) c₀.right
  obtain ⟨_,_,_,l⟩ := cross c₀ c s (Category.comp_id _) (Category.comp_id _)
  exact h₀.base h.source (h.room.charted c₀.pb h.target) (h.room.charted c.pb hx) l

lemma wide (h : SlipSquare e d) : Room q d where
  charted s hx := h.source.pullback hx h.target s
  dim s hx hd :=
    let c := mid e s
    (h.mini c hx).dimLE (h.source.pullback hx h.target s) (h.room.charted c.pb hx)
      (h.room.dim c.pb hx hd)

variable [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]

def along (c : Mid e s) (β : Op p) : Transform X X' :=
  fun _ m => ECy.pull c.i ∘ₗ (op β).app c.pb m

variable {β : Op p}

lemma rule (h : SlipSquare e d) (hβ : β.HasDegree d)
    (c : Mid e s) (g : Mid e t) (l : IsPullback j' f r j)
    (w : j ≫ x = y) (w' : j' ≫ x' = y')
    (hx : Charted X) (hy : Charted Y) :
    Rule l d (along c β) (along g β) := by
  obtain ⟨J,hJ,lv,li⟩ := cross c g l w w'
  have hx' := h.wide.charted s hx
  have hy' := h.wide.charted t hy
  have hc := h.room.charted c.pb hx
  have hg := h.room.charted g.pb hy
  have hci := h.mini c hx
  have hgi := h.mini g hy
  have dc {n m} (hd : DimLE X n) (e : n - m = d) : DimLE c.W m := by
    simpa only [← e,sub_sub_cancel] using h.room.dim c.pb hx hd
  have dg {n m} (hd : DimLE Y n) (e : n - m = d) : DimLE g.W m := by
    simpa only [← e,sub_sub_cancel] using h.room.dim g.pb hy hd
  have lvRule := (valid_op h.rep hβ).rule c.pb lv hx hc hy hg
  rw [(op β).app_congr _ g.pb (by rw [← Category.assoc,w]) hJ] at lvRule
  constructor
  · intro n n' dx _ dy _ hn hj z
    rw [along,along,LinearMap.comp_apply,LinearMap.comp_apply,
      lvRule.push dx (dc dx hn) dy (dg dy hn) hn hj,
      hci.pull_push hgi (hj.base lv.flip) li]
  · intro n n' dx _ hn hj z
    have hJm := MiniEtale.of_etale (ChartedAPI.etale_base hj lv.flip)
    have hjm := MiniEtale.of_etale (ChartedAPI.etale_base hj l.flip)
    rw [along,along,LinearMap.comp_apply,LinearMap.comp_apply,
      ← lvRule.pull dx (dc dx hn) hn hj,
      ← hjm.pull_comp hci, ← hgi.pull_comp hJm, li.w]
  · intro n n' m m' dx _ dy _ hn hm hj γ hγ z
    have eq : (γ.base lv.flip).base li.flip = γ.base l.flip := by
      rw [Op.base_base]
      simp only [c.right,g.right]
    have hγ' : (γ.base lv.flip).HasDegree (n'-m') := by
      rw [show n' - m' = n - m by omega]
      exact hγ.base _
    rw [along,along,LinearMap.comp_apply,LinearMap.comp_apply,
      ← lvRule.comm dx (dc dx hn) dy (dg dy hm) hn hm hj hγ,
      ← eq,
      hci.pull_cap hgi hc hg hx' hy' (hj.base lv.flip) (dg dy hm) hγ' li.flip]

lemma valid (h : SlipSquare e d) (hβ : β.HasDegree d) : (slip e β).Valid d where
  rule s t hx _ hy _ :=
    h.rule hβ (mid e s) (mid e (t.paste_horiz s)) t rfl rfl hx hy

lemma app (h : SlipSquare e d) (hβ : β.HasDegree d)
    (s : IsPullback x' r q x) {W : Space k} {u : W ⟶ D'} {v : W ⟶ X}
    (t : IsPullback u v p (x ≫ b)) (i : X' ⟶ W)
    (hi : i ≫ u = x' ≫ a) (hv : i ≫ v = r)
    (hx : Charted X) {n m : ℤ} (hd : DimLE X n) (hn : n - m = d) (z : ECy X n) :
    (slip e β).app s m z = ECy.pull i (ECy.cap (β.base t) m z) := by
  let c : Mid e s := ⟨_,_,_,t,_,hi,hv⟩
  have H := h.rule hβ (mid e s) c (.id_horiz r) (Category.id_comp _) (Category.id_comp _) hx hx
  have hd' : DimLE X' m := by
    simpa only [← hn,sub_sub_cancel] using h.wide.dim s hx hd
  have := H.pull hd hd' hn (ChartedAPI.etale_isIso _) z
  rw [ECy.pull_id,ECy.pull_id] at this
  exact this

lemma cap (h : SlipSquare e d) (hβ : β.HasDegree d)
    {W : Space k} {u : W ⟶ D'} {v : W ⟶ O}
    (t : IsPullback u v p b) (i : O' ⟶ W)
    (hi : i ≫ u = a) (hv : i ≫ v = q)
    {n m : ℤ} (hd : DimLE O n) (hn : n - m = d) (z : ECy O n) :
    (slip e β).cap m z = ECy.pull i (ECy.cap (β.base t) m z) := by
  have t' : IsPullback u v p (𝟙 _ ≫ b) := by rwa [Category.id_comp]
  simpa only [Tether.cap,Category.id_comp] using h.app hβ (.id_horiz q) t' i
    (by rw [hi,Category.id_comp]) hv h.target hd hn z

end SlipSquare

variable [BM (Space k)] [Biv (Space k)] [ChartChow k]

private def slipAt (β : Op p) {X X' : Space k} (r : X' ⟶ X)
    (x : X ⟶ D) (x' : X' ⟶ D') (e : x' ≫ p = r ≫ x) : Transform X X' :=
  let t := pb.isPullback p x
  fun _ m => ECy.pull (t.lift x' r e) ∘ₗ ECy.cap (β.base t) m

lemma slip_congr {O₂ O₂' : Space k} {q₂ : O₂' ⟶ O₂} {a₂ : O₂' ⟶ D'} {b₂ : O₂ ⟶ D}
    (e : a ≫ p = q ≫ b) (e₂ : a₂ ≫ p = q₂ ≫ b₂) (β : Op p)
    {X X' : Space k} {r : X' ⟶ X} {x : X ⟶ O} {x' : X' ⟶ O'}
    {x₂ : X ⟶ O₂} {x₂' : X' ⟶ O₂'}
    (s : IsPullback x' r q x) (s₂ : IsPullback x₂' r q₂ x₂)
    (h : x ≫ b = x₂ ≫ b₂) (h' : x' ≫ a = x₂' ≫ a₂) :
    (slip e β).app s = (slip e₂ β).app s₂ := by
  change slipAt β r (x ≫ b) (x' ≫ a) (by
      rw [Category.assoc,e,← Category.assoc,s.w,Category.assoc]) =
    slipAt β r (x₂ ≫ b₂) (x₂' ≫ a₂) (by
      rw [Category.assoc,e₂,← Category.assoc,s₂.w,Category.assoc])
  congr 1

end Cup.Tether
end OAI.NumberTheory.Langlands.AG
