module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.GeomLaws
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-! Covers and triangle at finite stages. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Geom
open Filter Sheet Sheet.Arr
open scoped Classical TensorProduct

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]
variable (G : Geom T C) (n : ℕ) {s t u : Finset ℕ} {A B H : HMat ℕ}
variable {x y z : T.A} {p q : Wall ℤ}

theorem images {f g : C.Arr}
    (h : G.Acts n s A H x f) (k : G.Acts n s B H y g)
    (d : ∃ a ∈ G.V n s A, ∃ b ∈ G.V n s B, z = x*a + y*b) :
    (G.gen n s H z).im ≤ f.im ⊔ g.im := by
  obtain ⟨a,ha,b,hb,rfl⟩ := d
  rw [G.gen_add n (h.mem ha) (k.mem hb), ← h.comp_gen ha, ← k.comp_gen hb]
  exact (im_add_le ..).trans (sup_le_sup (im_comp_le_im ..) (im_comp_le_im ..))

section
variable [C.Ranked]

theorem filling (hs : ↑s ⊆ G.pool)
    (a : (D s).Valid A) (b : (D s).Valid B) (c : (D s).Valid H)
    (nb : 0 ≤ B) (nc : 0 ≤ H) :
    ∀ᶠ n in G.F, ∀ x ∈ T.level n B, ∀ y ∈ T.level n H, T.Bpf x y →
      ∀ f g, G.Acts n s (A+B) (A+B+H) y f → G.Acts n s (A+H) (A+H+B) x g →
      (G.X n s A).full ≠ ⊥ → f.im ⊔ g.im = (G.X n s (A+B+H)).full := by

  by_cases pa : A.PosDefOn s
  case neg =>
    filter_upwards [G.rk hs a] with n r x _ y _ _ f g _ _ ne
    rw [HMat.detP_of_not_posDef (mt HMat.posDef_restr_iff.mp pa), Ob.rk_eq_zero] at r
    exact (ne r).elim
  filter_upwards [(G.inp.cover (G.col hs) a b c pa nb nc).filter_mono G.le,
    G.vPos hs (a.add b) (pa.of_le (le_add_of_nonneg_right nb)),
    G.vPos hs (a.add c) (pa.of_le (le_add_of_nonneg_right nc))]
    with n fill b' c' x hx y hy p f g h k _
  rw [add_right_comm] at k
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [← h.on.tgt]; exact im_le_full _
  · rw [← k.on.tgt]; exact im_le_full _
  refine (G.data n s (A+B+H)).cop.full_le fun v ↦ ?_
  rw [← G.gen_coe]
  apply G.images n h k
  obtain ⟨z,hz,w,hw,e⟩ := fill x hx y hy p v (G.vLevel _ _ _ v.property)
  exact ⟨z, b'.symm ▸ hz, w, c'.symm ▸ hw, e⟩



variable [T.Laws]

theorem cover (hs : ↑s ⊆ G.pool) :
    WallRep.ECover G.F (fun n ↦ (G.W n).wall s) (D s) := by
  intro A p q a hp hq alt
  have np : 0 ≤ p.wt := smul_nonneg hp.nonneg (QMat.sq_nonneg _)
  have nq : 0 ≤ q.wt := smul_nonneg hq.nonneg (QMat.sq_nonneg _)
  filter_upwards [G.filling hs a hp.wt hq.wt np nq, G.wall hs hp, G.wall hs hq,
    (G.inp.alt (G.col hs) hp hq alt).filter_mono G.le,
    G.Dacts hs (a.step hp) hq, G.Dacts hs (a.step hq) hp] with n f x y b d d'
  exact f _ x _ y b _ _ d d'

theorem markCover (hs : ↑s ⊆ G.pool) :
    WallRep.EMarkCover G.F (fun n ↦ (G.W n).wall s) (D s) (grades s)
      (fun n ↦ G.mark n s) := by
  intro A B x y a b _ p
  filter_upwards [G.filling hs a b b p.nonneg p.nonneg,
    G.exhaust hs b p.left, G.exhaust hs b p.right,
    G.Macts hs (a.add b) b p.right, G.Macts hs (a.add b) b p.left]
    with n f hx hy d d'
  exact f _ hx _ hy p.bpf _ _ d d'

theorem standard [C.Compatible KB] : Padded.EStandard G.F G.W G.pool D grades where
  toELaws := G.elaws
  sym := G.sym
  cover hs := G.cover hs
  markCover hs := G.markCover hs

end

theorem triangle [T.Laws] (e : Tri) (hs : ↑e.z ⊆ G.pool) :
    ∀ᶠ n in G.F, e.Holds ((G.W n).wall e.z) := by
  have a := e.valid
  have p := e.step_p
  have q := e.step_q
  have r := e.step_r
  filter_upwards [(G.inp.triangle (G.col hs _ e.left) (G.col hs _ e.right) e.ne
      e.k e.t e.rat e.pos e.lt).filter_mono G.le,
    G.Dacts hs (a.back p) p, G.Dacts hs (a.back q) q, G.Dacts hs (a.back r) r,
    G.vPos hs (a.back p) e.pd_p, G.vPos hs (a.back q) e.pd_q]
    with n tri vp vq vr p' q'
  rw [sub_add_cancel] at vp vq vr
  refine (G.data n e.z (e.A - e.r.wt)).cop.im_le (a:=G.d n e.z e.r (e.A-e.r.wt)) vr.on.src fun v ↦ ?_
  rw [← G.gen_coe, vr.comp_gen v.property]
  apply G.images n vp vq
  obtain ⟨x,hx,y,hy,j⟩ := tri v (G.vLevel _ _ _ v.property)
  exact ⟨x, by rw [p']; exact hx, y, by rw [q']; exact hy, j⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Geom
