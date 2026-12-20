module

public import OAI.NumberTheory.BSD.C07.Pair.One.Input
import OAI.NumberTheory.BSD.C07.Pair.One.Exact
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Replacement, grid; conclusion of single-pair frequency argument
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C07

open HeckeWeil.AR Set Filter

universe u

variable {G : Type*} {L : Type u} [RankLat L]

namespace PairOne

/-- Replacement conclusions for a diagonal D, packet V, and
triangle T at the packet label. -/
structure Replace (D V T : L) (w : ℝ) : Prop where
  length : len (D ⊓ V) = w
  contains : D ⊓ V ≤ T
  replace : T ≤ D ⊔ V

/-- Force replacement by a lower bound on tangent length,
given complementary upper bounds. -/
theorem replace_of_bounds {D V T : L} {w b : ℝ}
    (hl : b + w ≤ len (D ⊓ T))
    (hd : len (D ⊓ V) ≤ w)
    (ht : gap T V ≤ b) :
    Replace D V T w := by
  have le : D ⊓ T ⊓ V ≤ D ⊓ V := inf_le_inf inf_le_left le_rfl
  have hm := (len_mono le).trans hd
  have bg : b ≤ gap (D ⊓ T) V := by rw [gap_eq]; cash only [hl,hm]
  have ge : gap (D ⊓ T) V = gap T V :=
    (gap_mono_left inf_le_right V).antisymm (ht.trans bg)
  have hm' : w ≤ len (D ⊓ T ⊓ V) := by
    cash only [gap_eq (D ⊓ T) V,ge,ht,hl]
  refine ⟨hd.antisymm (hm'.trans (len_mono le)), ?_, ?_⟩
  · rw [← eq_of_len_eq le ((len_mono le).antisymm (hd.trans hm'))]
    exact inf_le_left.trans inf_le_right
  · rw [gap_eq_sup, gap_eq_sup, sub_left_inj] at ge
    have eq : D ⊓ T ⊔ V = T ⊔ V := eq_of_len_eq (sup_le_sup inf_le_right le_rfl) ge
    exact le_trans le_sup_left (eq.ge.trans (sup_le_sup inf_le_left le_rfl))

structure Quarter (A C e : ℝ) : Prop where
  a : 0 < A
  c : 0 < C
  bound : e ≤ harm A C / 4

namespace Quarter

variable {A C e : ℝ} (he : Quarter A C e)
include he

theorem left : e < A / 4 := by cash only [he.bound,harm_lt_left he.a he.c]
theorem right : e < C / 4 := by cash only [he.bound,harm_lt_right he.a he.c]
theorem ok : e ≤ harm A C := by cash only [he.bound,harm_pos he.a he.c]

theorem half {A' C' : ℝ} (ha : A / 2 ≤ A') (hc : C / 2 ≤ C') :
    e ≤ harm A' C' := by
  apply le_trans _ (min_half_le_harm ((half_pos he.a).trans_le ha) ((half_pos he.c).trans_le hc))
  cash only [he.left,he.right,ha,hc]

end Quarter
end PairOne

namespace DiagSystem

open Coupling PairOne

variable [Infinite G] {ν cap l e d : ℝ} {p : Coupling L G} {a : Age L}
  (S : DiagSystem.{u} G ν)

/-- Horizontal gate on shortening. -/
theorem gate_of_shave {L' : Type u} [RankLat L'] {q : Coupling L' G} {a' : Age L'}
    (hp : S.valid p a) (hq : S.valid q a') {g : G} {f : L → L'}
    (s : p.ShortensAge a q a' g d f) (hd : 0 ≤ d)
    (hc : cap ∈ Icc 0 a.height) (hl : ν ≤ l)
    (he : e ≤ harm q.v.width q.h.width) (hv : e + d < p.v.width) :
    p.diag a cap l e ⊓ p.h.pkt g d ≤ p.v.pkt g (e + d) := by
  have hc' : cap ∈ Icc 0 a'.height := s.height ▸ hc
  have hl' := S.pos.trans_le hl
  have hv' := he.trans (harm_le_left q.v.pos q.h.pos)
  have hh' := he.trans (harm_le_right q.v.pos q.h.pos)
  have hh : e + d ≤ p.h.width := s.width.symm ▸ add_le_add hh' le_rfl
  have he' : e ≤ harm p.v.width p.h.width :=
    he.trans (harm_mono q.v.pos q.h.pos s.vwidth.ge
      ((le_add_of_nonneg_right hd).trans s.width.ge))
  have rep : Replace (p.diag a cap l e) (p.h.pkt g d) (p.tri a cap l (e + d) g)
      (p.density a * d * primitive l e cap) := by
    apply replace_of_bounds (b := p.density a * area l e cap)
    · apply le_trans _ (S.overlap_bound hp hl hc hv hh (le_add_of_nonneg_right hd) g)
      unfold tangent; exact le_of_eq (by ring)
    · have lt := len_mono (s.omitting_le_map (cap := cap) (l := l) (e := e) (S.fits hp))
      rw [S.omitting_eq hq hl hc' he, s.len_map, gap_eq,
        S.len_diag hq hl hc' he, S.len_diag hp hl hc he',
        s.width, s.vwidth, ← s.density_eq hd] at lt
      cash only [lt]
    · rw [← s.len_map, s.map_tri (S.fits hp) hd, add_sub_cancel_right,
        (S.fits hq).len_tri hl' hc' hv' hh', s.density_eq hd]
  exact rep.contains.trans (tri_le_v hl'.le g)

theorem inf_vertical_le (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height) (hl : ν ≤ l)
    (he : Quarter p.v.width p.h.width e) (g : G)
    (hd : 0 ≤ d) (hd' : d ≤ p.v.width / 4) :
    len (p.diag a cap l e ⊓ p.v.pkt g d) ≤ p.density a * d * primitive l e cap := by
  have hr : Room p.v.width p.h.width d := ⟨he.c,hd,by cash only [hd',he.a]⟩
  have hf := (S.transfer_top hp).fill le_top (S.fits hp) hr g (Or.inr rfl) (S.pos.trans_le hl) hc
    (he.half (by cash only [hd',he.a]) (half_le_self he.c.le))
  rw [S.omitting_eq hp hl hc he.ok, gap_eq, S.len_diag hp hl hc he.ok] at hf
  cash only [hf]

/-- Vertical replacement. Even for d large relative to horizontal
width: first widen horizontally. Then by the horizontal gate in this
widened system, the tangent intersection needed will transfer back
by shortening at a different label without losing length. -/
theorem vertical (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height) (hl : ν ≤ l)
    (he : Quarter p.v.width p.h.width e) (g : G)
    (hd : 0 ≤ d) (hd' : d ≤ p.v.width / 4) :
    Replace (p.diag a cap l e) (p.v.pkt g d) (p.tri a cap l (e + d) g)
      (p.density a * d * primitive l e cap) := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn
    (show d < p.v.width / 2 - e by cash only [hd',he.left])
  have hδ₀ := hd.trans_lt hδ
  obtain ⟨L',inst,q,a',hq,t⟩ := S.widen hp δ (by exact_mod_cast hδ₀)
  obtain ⟨i,hi⟩ := exists_ne g
  obtain ⟨f,s⟩ := t i
  have hc' : cap ∈ Icc 0 a'.height := s.height.symm ▸ hc
  have hl' := S.pos.trans_le hl
  have hv : e + d < q.v.width := by cash only [hd',he.left,he.a,s.vwidth]
  have hh : e + d ≤ q.h.width := by cash only [hδ,s.width,he.right,he.c]
  let D := q.diag a' cap l e
  let T := q.tri a' cap l (e + d) g
  have gate : D ⊓ q.h.pkt i δ ≤ q.v.pkt i (e + δ) :=
    S.gate_of_shave hq hp s hδ₀.le hc' hl he.ok (by cash only [hδ',s.vwidth,he.a])
  have disj : Disjoint (D ⊓ T) (q.h.pkt i δ) := by
    have ht : T ≤ q.v.pkt g (q.v.width - (e + δ)) :=
      (tri_le_v hl'.le g).trans (q.v.mono g (by cash only [hδ,hδ',s.vwidth]))
    intro z hD hK
    obtain ⟨hD,hT⟩ := le_inf_iff.mp hD
    exact (q.v.isCompl_pkt hi (e + δ)).disjoint ((le_inf hD hK).trans gate) (hT.trans ht)
  have ht : f T = p.tri a cap l (e + d) g := s.map_tri_of_ne (S.fits hq) hi.symm
  apply replace_of_bounds (b := p.density a * area l e cap) _
    (S.inf_vertical_le hp hc hl he g hd hd')
  · rw [← ht, ← s.vpkt, ← s.density_eq hδ₀.le]
    apply (s.gap_le ..).trans
    unfold T
    rw [(S.fits hq).gap_tri_v hl' hc' hv.le hh _ ⟨hd,by cash only [hd',he.a,s.vwidth]⟩,
      add_sub_cancel_right]
  · calc
      _ = q.density a' * tangent l (e + d) e cap := by
        rw [s.density_eq hδ₀.le]; unfold tangent; ring
      _ ≤ len (D ⊓ T) := S.overlap_bound hq hl hc' hv hh (le_add_of_nonneg_right hd) g
      _ = len (f (D ⊓ T)) := ((s.len_eq_iff _).mpr disj).symm
      _ ≤ _ := len_mono (le_inf
        ((s.mono inf_le_left).trans (s.map_diag_le (S.fits hq) hδ₀.le))
        ((s.mono inf_le_right).trans ht.le))

open scoped Topology

omit [Infinite G] in
theorem le_pkt (P : Panel L G) (g : G) (t : ℝ) {z : L}
    (h : ∀ r > t, z ≤ P.pkt g r) : z ≤ P.pkt g t := by
  rw [← gap_eq_zero, gap_eq_sup]
  refine sub_eq_zero.mpr (le_antisymm ?_ (len_mono le_sup_right))
  have hc : Continuous (fun t => len (P.pkt g t)) := by
    simp_rw [P.len_pkt]
    fun_prop
  have ht : Tendsto _ (𝓝[>] t) (𝓝 (len (P.pkt g t))) := hc.continuousAt.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin
    (fun r hr => len_mono (sup_le (h r hr) (P.mono g (le_of_lt hr)))))

theorem gate (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height) (hl : ν ≤ l)
    (he : Quarter p.v.width p.h.width e) (g : G) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ e) :
    p.diag a cap l e ⊓ p.h.pkt g k ≤ p.v.pkt g (e + k) := by
  refine le_pkt _ _ _ fun r hr => ?_
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn
    (show k < min (r - e) (min (p.v.width / 2) (p.h.width / 2)) by
      cash only [hr,hk',he.left,he.right,he.a,he.c])
  have hδ₀ := hk.trans_lt hδ
  obtain ⟨L',inst,q,a',hq,t⟩ := S.narrow hp δ (by exact_mod_cast hδ₀) (by cash only [hδ',he.c])
  obtain ⟨f,s⟩ := t g
  have he' : e ≤ harm q.v.width q.h.width :=
    he.half (by cash only [s.vwidth,he.a]) (by cash only [s.width,hδ'])
  apply le_trans (inf_le_inf le_rfl (p.h.mono g hδ.le))
  exact (S.gate_of_shave hp hq s hδ₀.le hc hl he' (by cash only [hδ',he.left,he.a])).trans
    (p.v.mono g (by cash only [hδ']))

theorem span (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height) (hl : ν ≤ l)
    (he : Quarter p.v.width p.h.width e) (he₀ : 0 ≤ e)
    (s : Finset G) (hd : 0 ≤ d) (hd' : d ≤ harm p.v.width p.h.width / 4)
    (hs : s.card * d = p.v.width + p.h.width) :
    (s.sup fun i => p.diag a cap l e ⊓ p.v.pkt i d) = p.diag a cap l e := by
  obtain ⟨g,hg⟩ := Infinite.exists_notMem_finset s
  have plan : Plan p.v.width p.h.width 0 g s (fun _ => d) (fun _ => e + d) := by
    refine ⟨⟨he.c,le_rfl,he.a⟩,hg,fun _ _ => hd,fun _ _ => add_nonneg he₀ hd, ?_, ?_⟩
    · rw [sub_zero]
      exact fun _ _ => by cash only [he.bound, hd, hd']
    · rw [sub_zero, Finset.sum_const, nsmul_eq_mul, hs]
  have hd'' : d ≤ p.v.width / 4 := by cash only [hd', harm_le_left he.a he.c]
  let x i := p.diag a cap l e ⊓ p.v.pkt i d
  have rep (i) := S.vertical hp hc hl he i hd hd''
  have hx (i) : x i ≤ p.rect i d (e + d) :=
    le_inf inf_le_right ((rep i).contains.trans (tri_le_h (S.pos.trans_le hl).le i))
  have eq := (S.transfer_top hp).direct plan (fun i _ => hx i)
  rw [p.v.pkt_zero, gap_of_ge bot_le, len_bot, sub_zero] at eq
  apply eq_of_len_eq (Finset.sup_le fun _ _ => inf_le_left)
  rw [eq, Finset.sum_congr rfl (fun i _ => (rep i).length),
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_left_comm _ (p.density a) d,
    hs, S.len_diag hp hl hc he.ok]

theorem grid (hp : S.valid p a) (hc : cap ∈ Icc 0 a.height) (hl : ν ≤ l)
    (he : Quarter p.v.width p.h.width e)
    (s : Finset G) (hd' : d ≤ harm p.v.width p.h.width / 4)
    (hs : p.v.width + p.h.width ≤ s.card * d) :
    p.diag a cap l e ≤
      ⨆ (g ∈ s) (u : ℝ) (_ : 0 ≤ u) (_ : u ≤ cap) (_ : l * u ≤ e),
        a.boxlet u ⊓ p.rect g d (e - l * u + d) := by
  have hl' := S.pos.trans_le hl
  rcases le_total e 0 with he₀|he₀
  · rw [diag_of_nonpos hl'.le he₀]; exact bot_le
  let t := min cap (e / l)
  have ht : t ∈ Icc 0 a.height := ⟨le_min hc.1 (div_nonneg he₀ hl'.le), min_le_of_left_le hc.2⟩
  have hit : p.diag a cap l e ≤ p.diag a t l e :=
    diag_le fun g _ hu huc _ hb _ hc he =>
      p.rect_le_diag a g hu (le_min huc ((le_div_iff₀' hl').mpr (by cash only [hb,hc,he])))
        hb hc he
  let b := (p.v.width + p.h.width) / s.card
  have hn : 0 < (s.card : ℝ) := by cash only [hs,he.a,he.c]
  have hb : 0 ≤ b := div_nonneg (add_pos he.a he.c).le hn.le
  have hbd : b ≤ d := (div_le_iff₀' hn).mpr hs
  have hb' : b ≤ p.v.width / 4 := hbd.trans (by cash only [hd',harm_le_left he.a he.c])
  apply hit.trans
  rw [← S.span hp ht hl he he₀ s hb (hbd.trans hd') (mul_div_cancel₀ _ hn.ne')]
  refine Finset.sup_le fun g hg => ?_
  apply le_trans (le_inf inf_le_right
    ((S.vertical hp ht hl he g hb hb').contains.trans (tri_le_wing _)))
  rw [(S.fits hp).v_inf_wing]
  refine iSup₂_le fun u hu => ?_
  have he' : l * u ≤ e := (le_div_iff₀' hl').mp (hu.2.trans (min_le_right ..))
  exact le_iSup₂_of_le g hg (le_iSup₂_of_le u hu.1
    (le_iSup₂_of_le (hu.2.trans (min_le_left ..)) he'
      (inf_le_inf le_rfl (p.rect_mono g hbd (by cash only [hbd])))))

theorem touch (hp : S.valid p a) (hl : ν ≤ l) {s : ℝ}
    (he : l * a.height ≤ e) (hs : e ≤ s)
    (hs' : s ≤ harm p.v.width p.h.width / 2) (g : G) :
    total L * (s * (e - l * a.height) - 2 * e^2) / (p.v.width * p.h.width) ≤
      len (p.diag a a.height l e ⊓ p.rect g s s) := by
  have hl' := S.pos.trans_le hl
  have hw := hs'.trans (half_le_self (harm_pos p.v.pos p.h.pos).le)
  apply le_trans _ (len_mono (inf_le_inf le_rfl (tri_le_rect hl'.le g)))
  apply le_trans _ (S.overlap_bound hp hl ⟨a.pos.le,le_rfl⟩
    (hw.trans_lt (harm_lt_left p.v.pos p.h.pos))
    (hw.trans (harm_le_right p.v.pos p.h.pos)) hs g)
  rw [p.total_eq a, ← mul_assoc, mul_right_comm _ (p.v.width * p.h.width),
    mul_div_cancel_right₀ _ (mul_pos p.v.pos p.h.pos).ne', mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (p.density_nonneg a)
  apply le_trans _ (le_add_of_nonneg_left (area_nonneg hl' a.pos.le))
  apply le_trans _ (mul_le_mul_of_nonneg_left (primitive_bounds hl' a.pos.le).1 (sub_nonneg.mpr hs))
  rw [max_eq_left (sub_nonneg.mpr he), mul_left_comm (s - e)]
  apply mul_le_mul_of_nonneg_left _ a.pos.le
  cash only [he,hl',a.pos]

public theorem diagGood (hp : S.valid p a) : p.DiagGood a ν where
  direct := S.direct hp
  len_diag hc hc' hl he :=
    (S.len_diag hp hl ⟨hc,hc'⟩ he).trans (p.density_harm a _).symm
  len_inf_vert hc hc' hl he g _ hd hd' := by
    rw [(S.vertical hp ⟨hc,hc'⟩ hl ⟨p.v.pos,p.h.pos,he⟩ g hd hd').length, density]
    ring
  replace_vert hc hc' hl he g _ hd hd' :=
    (S.vertical hp ⟨hc,hc'⟩ hl ⟨p.v.pos,p.h.pos,he⟩ g hd hd').replace
  grid hc hc' hl he s _ _ :=
    S.grid hp ⟨hc,hc'⟩ hl ⟨p.v.pos,p.h.pos,he⟩ s
  gate hl he g _ :=
    S.gate hp ⟨a.pos.le,le_rfl⟩ hl ⟨p.v.pos,p.h.pos,he⟩ g
  touch hl := S.touch hp hl

end DiagSystem

public theorem pairOneGood : PairOneGood where
  diagGood S h := S.diagGood h

end OAI.NumberTheory.BSD.C07
